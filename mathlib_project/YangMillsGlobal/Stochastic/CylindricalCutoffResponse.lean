module

public import Mathlib.MeasureTheory.Function.L2Space
public import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
public import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
public import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffVersion
public import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.MetricSpace.Basic
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.CylindricalIntegration
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Spatially tested cutoff curvature responses -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

section FixedWindowRows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The fixed-window row cut-off of a kernel with a uniform operator bound on `(0,b]`
is bounded pointwise by that bound. -/
private theorem norm_cylindricalKernelRowOn_le_of_bound
    {b : ℝ} {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {C : ℝ≥0}
    (hC : ∀ s, s ∈ Ioc (0 : ℝ) b → ∀ y, ‖K s y‖ ≤ (C : ℝ)) (z : ℝ × Torus2) :
    ‖cylindricalKernelRowOn K j 0 b z‖ ≤ (C : ℝ) := by
  change ‖(Prod.fst ⁻¹' Ioc (0 : ℝ) b).indicator (cylindricalKernelRow K j) z‖ ≤ _
  by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) b
  · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint]
    calc
      _ ≤ ‖(K z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
        (K z.1 z.2).adjoint.le_opNorm _
      _ = ‖K z.1 z.2‖ := by rw [ContinuousLinearMap.adjoint.norm_map,
        (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
      _ ≤ _ := hC z.1 h z.2
  · rw [indicator_of_notMem h, norm_zero]
    exact C.coe_nonneg

private theorem volume_window_ne_top (b : ℝ) :
    (volume : Measure (ℝ × Torus2)) (Prod.fst ⁻¹' Ioc (0 : ℝ) b) ≠ ∞ := by
  have he : (Prod.fst ⁻¹' Ioc (0 : ℝ) b : Set (ℝ × Torus2)) =
      Ioc (0 : ℝ) b ×ˢ (univ : Set Torus2) := by
    ext z
    simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- `MemLp 2` of a fixed-window row from a.e. strong measurability and a uniform bound. -/
private theorem memLp_two_cylindricalKernelRowOn_of_bound
    {b : ℝ} {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {C : ℝ≥0}
    (hC : ∀ s, s ∈ Ioc (0 : ℝ) b → ∀ y, ‖K s y‖ ≤ (C : ℝ))
    (hmeas : AEStronglyMeasurable (cylindricalKernelRowOn K j 0 b)
      (volume : Measure (ℝ × Torus2))) :
    MemLp (cylindricalKernelRowOn K j 0 b) 2 (volume : Measure (ℝ × Torus2)) := by
  let μ : Measure (ℝ × Torus2) := volume
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) b
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  have hind : cylindricalKernelRowOn K j 0 b = A.indicator (cylindricalKernelRowOn K j 0 b) := by
    funext z
    by_cases h : z ∈ A
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact indicator_of_notMem h _
  have : IsFiniteMeasure (μ.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (volume_window_ne_top b)⟩
  rw [hind, memLp_indicator_iff_restrict hA.nullMeasurableSet]
  exact MemLp.of_bound (hmeas.mono_measure Measure.restrict_le_self) (C : ℝ)
    (ae_of_all _ fun z => norm_cylindricalKernelRowOn_le_of_bound hC z)

/-- Continuity in a parameter `x` of closed rows with a fixed window `Ioc 0 b`. -/
theorem continuous_fixedWindow_closedRows
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {b : ℝ} {K : P → ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)}
    (F : P → cylindricalIntervalClosure Y)
    (hF : ∀ x, (F x : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K x) j 0 b)
    (C : ℝ≥0)
    (hC : ∀ x s, s ∈ Ioc (0 : ℝ) b → ∀ y, ‖K x s y‖ ≤ (C : ℝ))
    (hCont : ∀ z : ℝ × Torus2,
      Continuous (fun x : P => cylindricalKernelRowOn (K x) j 0 b z)) :
    Continuous F := by
  let μ : Measure (ℝ × Torus2) := volume
  let f (x : P) : Lp Y 2 μ := F x
  let R (x : P) := cylindricalKernelRowOn (K x) j 0 b
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) b
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  let D := A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2))
  have hz (x : P) (z : ℝ × Torus2) (hn : z ∉ A) : R x z = 0 := indicator_of_notMem hn _
  have hM (x : P) (z : ℝ × Torus2) : ‖R x z‖ ≤ (C : ℝ) :=
    norm_cylindricalKernelRowOn_le_of_bound (hC x) z
  have hFin : (∫⁻ z, D z ∂μ) ≠ ∞ := by
    change (∫⁻ z, A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z ∂μ) ≠ ∞
    rw [lintegral_indicator_const hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_window_ne_top b)
  apply continuous_induced_rng.2
  change Continuous f
  apply continuous_iff_continuousAt.2
  intro x₀
  change Tendsto f (𝓝 x₀) (𝓝 (f x₀))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (f x₀)]
  have hMeas (u : P) : AEStronglyMeasurable (R u - R x₀) μ :=
    ((Lp.aestronglyMeasurable (f u)).congr (hF u)).sub
      ((Lp.aestronglyMeasurable (f x₀)).congr (hF x₀))
  let g (u : P) (z : ℝ × Torus2) := ‖R u z - R x₀ z‖ₑ ^ (2 : ℕ)
  have hlim : Tendsto (fun u => ∫⁻ z, g u z ∂μ) (𝓝 x₀) (𝓝 0) := by
    rw [← lintegral_zero (α := ℝ × Torus2) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' D ?_ ?_ hFin ?_
    · exact Eventually.of_forall fun u =>
        (show AEMeasurable (fun z => ‖(R u - R x₀) z‖ₑ) μ from (hMeas u).enorm).pow_const _
    · refine Eventually.of_forall fun u => ae_of_all _ fun z => ?_
      by_cases h : z ∈ A
      · change ‖R u z - R x₀ z‖ₑ ^ (2 : ℕ) ≤ A.indicator
          (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z
        rw [indicator_of_mem h, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * (C : ℝ))) ?_ 2
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith [hM u z, hM x₀ z])
      · simp only [g, hz u z h, hz x₀ z h, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hp (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
        exact_mod_cast ENNReal.rpow_natCast s 2
      have hc : Continuous (fun u : P => ‖R u z - R x₀ z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hCont z).sub (continuous_const (y := R x₀ z))).enorm
      simpa only [g, sub_self, enorm_zero, hp,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto x₀
  have hnorm (u : P) :
      eLpNorm (⇑(f u) - ⇑(f x₀)) 2 μ = (∫⁻ z, g u z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hF u).sub (hF x₀)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMeas u),
      ENNReal.toReal_ofNat]
    simp only [g, Pi.sub_apply]
    congr 1
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R u z - R x₀ z‖ₑ 2
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

/-- Terminal-point version: `P = Torus2`, rows built from `MemLp` and the closure-membership
lemma for each `x`, then continuity in `x`. -/
private theorem exists_continuous_closedRows_fixedWindow
    {b : ℝ} {K : Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)}
    (C : ℝ≥0)
    (hC : ∀ x s, s ∈ Ioc (0 : ℝ) b → ∀ y, ‖K x s y‖ ≤ (C : ℝ))
    (hRow : ∀ x, ∃ G : cylindricalIntervalClosure Y,
      (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (K x) j 0 b)
    (hCont : ∀ z : ℝ × Torus2,
      Continuous (fun x : Torus2 => cylindricalKernelRowOn (K x) j 0 b z)) :
    ∃ F : Torus2 → cylindricalIntervalClosure Y, Continuous F ∧
      ∀ x, (F x : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (K x) j 0 b := by
  choose F hF using hRow
  exact ⟨F, continuous_fixedWindow_closedRows (K := K) F hF C hC hCont, hF⟩

end FixedWindowRows

section Envelope

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance cutoffEnvelopeOperatorGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance cutoffEnvelopeOperatorSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The torus heat kernel is uniformly bounded over any compact positive lag window. -/
theorem exists_bound_torusHeatKernel_positive_lag {δ b : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ τ ∈ Icc δ b, ∀ y, ‖torusHeatKernel τ y‖ ≤ (C : ℝ) := by
  let A : Set (ℝ × (Fin 2 → ℝ)) := Icc δ b ×ˢ Icc 0 (fun _ => 2 * Real.pi)
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hs : A ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    fun _ hz => ⟨hδ.trans_le hz.1.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn
    (contDiffOn_torusHeatKernel_lift.continuousOn.mono hs)
  refine ⟨C.toNNReal, fun τ hτ y => ?_⟩
  let z (j : Fin 2) : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (y j)
  have hz : z ∈ Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi) := by
    refine ⟨fun j => (AddCircle.equivIco _ _ (y j)).2.1, fun j => ?_⟩
    have h : z j < (0 : ℝ) + 2 * Real.pi := (AddCircle.equivIco _ _ (y j)).2.2
    rw [zero_add] at h
    exact h.le
  have he : torusProj z = y := funext fun _ => AddCircle.coe_equivIco
  have h := hC (τ, z) ⟨hτ, hz⟩
  change ‖torusHeatKernel τ (torusProj z)‖ ≤ C at h
  rw [he] at h
  exact h.trans (Real.le_coe_toNNReal _)

private theorem exists_curvatureGrowthFactor
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1) (hbT : b ≤ T) :
    ∃ G : ℝ≥0, ∀ r ∈ Ioo (0 : ℝ) b,
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ s in r..b, ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖)) ≤ (G : ℝ) := by
  obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
  let M := (C : ℝ) * b ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2)
  refine ⟨⟨Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * M), Real.exp_nonneg _⟩, ?_⟩
  intro r hr
  exact Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (hC r b hr.1.le hr.2.le hbT) (by positivity))

/-- The initial curvature response at one positive cutoff is uniformly
bounded, using the zero strip before the kernel has a singular lag. -/
private theorem IsInitialClassFlow.exists_norm_rhoEps_smul_curvatureKernel_le
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc (0 : ℝ) b, ∀ y x : Torus2,
      ‖rhoEps ρ ε (b - r) • q r y b x‖ ≤ (C : ℝ) := by
  obtain ⟨G, hG⟩ := exists_curvatureGrowthFactor hI hκ hbT
  obtain ⟨D, hD⟩ := exists_bound_torusHeatKernel_positive_lag (b := b) (sq_pos_of_pos hε)
  refine ⟨G * D, fun r hr y x => ?_⟩
  have hlag : 0 ≤ b - r := sub_nonneg.2 hr.2
  by_cases hsmall : b - r ≤ ε ^ 2
  · rw [rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨hlag, hsmall⟩, zero_smul, norm_zero]
    exact NNReal.coe_nonneg _
  · have hlarge := lt_of_not_ge hsmall
    have hpos := (sq_pos_of_pos hε).trans hlarge
    have hrb : r < b := sub_pos.1 hpos
    have hρmem : rhoEps ρ ε (b - r) ∈ Icc (0 : ℝ) 1 :=
      hρ.2.1 _ (mul_nonneg (zpow_nonneg hε.le _) hlag)
    have hQ : ‖q r y b x‖ ≤ (G : ℝ) * (D : ℝ) := by
      have hp := (torusHeatKernel_pos hpos (x - y)).le
      have hkernel := hD (b - r) ⟨hlarge.le, sub_le_self b hr.1.le⟩ (x - y)
      rw [Real.norm_of_nonneg hp] at hkernel
      exact ((Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hI.1.2.1 hq
          hr.1 hrb hbT y x).trans
        (mul_le_mul_of_nonneg_right (hG r ⟨hr.1, hrb⟩) hp)).trans
        (mul_le_mul_of_nonneg_left hkernel G.coe_nonneg)
    rw [norm_smul, NNReal.coe_mul, Real.norm_of_nonneg hρmem.1]
    exact (mul_le_mul hρmem.2 hQ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Envelope

section CutoffResponse

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

noncomputable local instance responseOperatorGroup : NormedAddCommGroup (Y →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance responseOperatorSpace : NormedSpace ℝ (Y →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The response cutoff near the terminal time, extended by zero for source
times beyond the terminal time. -/
private noncomputable def initialCutoffResponseKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ) (ε b : ℝ)
    (x : Torus2) (r : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  if r < b then rhoEps ρ ε (b - r) • K r y b x else 0

private theorem kernelSmoothOnPositiveTails_initialCutoffResponse
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε : ℝ} (hε : 0 < ε) {b : ℝ≥0} (hbT : (b : ℝ) ≤ T) (x : Torus2) :
    KernelSmoothOnPositiveTails (initialCutoffResponseKernel K ρ ε b x) b := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let A : Set (ℝ × X) := Ioo 0 (b : ℝ) ×ˢ univ
  let B : Set (ℝ × X) := Ioi ((b : ℝ) - ε ^ 2) ×ˢ univ
  let J (z : ℝ × X) := initialCutoffResponseKernel K ρ ε b
    (torusProj ξ) z.1 (torusProj z.2)
  have hδ : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hCover : Ioi (0 : ℝ) ×ˢ (univ : Set X) ⊆ A ∪ B := by
    intro z hz
    by_cases h : z.1 < (b : ℝ)
    · exact Or.inl ⟨⟨hz.1, h⟩, mem_univ _⟩
    · exact Or.inr ⟨(sub_lt_self _ hδ).trans_le (le_of_not_gt h), mem_univ _⟩
  have hρc : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X => rhoEps ρ ε ((b : ℝ) - z.1)) :=
    hρc.comp (contDiff_const.sub contDiff_fst)
  let g (z : ℝ × X) : ℝ × X × ℝ × X := (z.1, z.2, b, ξ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hRaw := hK.1.comp (s := A) hg.contDiffOn (fun _ hz => ⟨hz.1.1, hz.1.2, hbT⟩)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A := by
    refine (hcoeff.contDiffOn.smul hRaw).congr fun z hz => ?_
    exact if_pos hz.1.2
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) J B := by
    have hzero : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × X => (0 : Y →L[ℝ] Y)) B :=
      contDiffOn_const
    refine hzero.congr fun z hz => ?_
    have hz₁ : (b : ℝ) - ε ^ 2 < z.1 := hz.1
    by_cases h : z.1 < (b : ℝ)
    · simp only [J, initialCutoffResponseKernel, if_pos h]
      rw [rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨sub_nonneg.2 h.le, by linarith⟩, zero_smul]
    · exact if_neg h
  intro r hr
  exact ⟨Ioi 0, isOpen_Ioi, fun _ hu => hr.1.trans_le hu.1,
    (hA.union_of_isOpen hB (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Ioi.prod isOpen_univ)).mono hCover⟩

private theorem continuous_initialCutoffResponse_row_terminal
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T b : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K) (hbT : b ≤ T) (ρ : ℝ → ℝ) (ε : ℝ)
    (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) :
    Continuous (fun x : Torus2 =>
      cylindricalKernelRowOn (initialCutoffResponseKernel K ρ ε b x) j 0 b z) := by
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) b
  · simp only [cylindricalKernelRowOn, indicator_of_mem
      (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz), cylindricalKernelRow_eq_adjoint]
    by_cases h : z.1 < b
    · obtain ⟨η, hη⟩ := torusProj_surjective z.2
      let g (ξ : Fin 2 → ℝ) := (z.1, η, b, ξ)
      have hg : Continuous g :=
        continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hLift : Continuous (fun ξ : Fin 2 → ℝ => K z.1 z.2 b (torusProj ξ)) := by
        rw [← hη]
        exact continuousOn_univ.1 (hK.1.continuousOn.comp hg.continuousOn
          (fun _ _ => ⟨hz.1, h, hbT⟩))
      have hRaw : Continuous (fun x : Torus2 => K z.1 z.2 b x) :=
        continuous_of_continuous_comp_torusProj hLift
      have hCont : Continuous (fun x : Torus2 => initialCutoffResponseKernel K ρ ε b x z.1 z.2) := by
        simp only [initialCutoffResponseKernel, if_pos h]
        exact (continuous_const : Continuous (fun _ : Torus2 =>
          rhoEps ρ ε (b - z.1))).smul hRaw
      exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Y) (F := Y)).continuous.comp
        hCont).clm_apply continuous_const
    · simp only [initialCutoffResponseKernel, if_neg h]
      exact continuous_const
  · simp only [cylindricalKernelRowOn, indicator_of_notMem
      (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) b from hz)]
    exact continuous_const

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance responseOneFormOperatorGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance responseOneFormOperatorSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- At fixed `ε > 0`, each standard-basis row of the curvature response has a
cylindrical-closure representative continuous in the terminal point `x`. At each `x`,
the representative agrees almost everywhere with the corresponding row of
`rhoEps ρ ε (b - r) • q r y b x` on the time window `(0, b]`. -/
theorem IsInitialClassFlow.exists_continuous_cutoffCurvatureResponse_initialInputs
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ j, Continuous (fun x => F x j)) ∧
      ∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) j 0 b := by
  let J := initialCutoffResponseKernel q ρ ε b
  obtain ⟨M, hM⟩ := hI.exists_norm_rhoEps_smul_curvatureKernel_le hκ hbT hq hρ hε
  have hBound (x : Torus2) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖J x r y‖ ≤ (M : ℝ) := by
    by_cases h : r < (b : ℝ)
    · simpa only [J, initialCutoffResponseKernel, if_pos h] using hM r hr y x
    · simp only [J, initialCutoffResponseKernel, if_neg h, norm_zero]
      exact M.coe_nonneg
  have hRows (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) (x : Torus2) :
      ∃ F : cylindricalIntervalClosure (OneFormVal 𝔤),
        (F : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (J x) j 0 b := by
    have hS := kernelSmoothOnPositiveTails_initialCutoffResponse hq hρ hε hbT x
    have hP := memLp_cylindricalKernelInitialRow_of_power hb hS j (γ := 0) le_rfl
      (by norm_num) M (fun r hr y => by
        simpa only [neg_zero, Real.rpow_zero, mul_one] using hBound x r hr y)
    exact ⟨cylindricalKernelInitialInput hb hS hP, hP.coeFn_toLp⟩
  choose F hF using hRows
  refine ⟨fun x j => F j x, fun j => ?_, fun x j => ?_⟩
  · exact continuous_fixedWindow_closedRows (K := J) (F j) (hF j) M hBound
      (continuous_initialCutoffResponse_row_terminal hq hbT ρ ε j)
  · refine (hF j x).trans (Eventually.of_forall fun z => ?_)
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)
    · have hJ : J x z.1 z.2 = rhoEps ρ ε ((b : ℝ) - z.1) • q z.1 z.2 b x := by
        by_cases h : z.1 < (b : ℝ)
        · exact if_pos h
        · have he : z.1 = (b : ℝ) := le_antisymm hz.2 (le_of_not_gt h)
          change (if z.1 < (b : ℝ) then _ else 0) = _
          rw [if_neg h, he, sub_self,
            rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨le_rfl, sq_nonneg ε⟩, zero_smul]
      simp only [cylindricalKernelRowOn, indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz), cylindricalKernelRow_eq_adjoint, hJ]
    · simp only [cylindricalKernelRowOn, indicator_of_notMem
        (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz)]

end CutoffResponse

section TerminalIntegral

variable {A Y Ω : Type*} [TopologicalSpace A] [CompactSpace A]
  [MeasurableSpace A] [BorelSpace A] {ν : Measure A} [IsFiniteMeasure ν]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

/-- Testing continuous cylindrical response rows and integrating in a
compact terminal parameter commutes almost surely with the original
Wiener integral. -/
private theorem IsCylindricalWiener.exists_measurable_cylindricalVectorIntegral_terminalTest
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, Continuous (fun x => F x j))
    (L : A → Y →L[ℝ] ℝ) (hL : Continuous L) :
    ∃ X : A × Ω → Y, Measurable X ∧
      (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
      Integrable (fun p : A × Ω => L p.1 (X p)) (ν.prod P) ∧
      (fun ω => ∫ x, L x (X (x, ω)) ∂ν) =ᵐ[P]
        (hW.cylindricalIntegration (∫ x, cylindricalVectorTest (F x) (L x) ∂ν) : Ω → ℝ) := by
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨X, hX, hVersion⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_family_of_continuous F hF
  let E (x : A) := cylindricalVectorTest (F x) (L x)
  have hE : Continuous E := by
    unfold E cylindricalVectorTest
    exact continuous_finsetSum Finset.univ fun j _ =>
      (hL.clm_apply continuous_const).smul (hF j)
  have hEInt : Integrable E ν :=
    hE.integrable_of_hasCompactSupport (.of_compactSpace _)
  let I := hW.cylindricalIntegration.toContinuousLinearMap
  let Z (p : A × Ω) := L p.1 (X p)
  have hZ : Measurable Z := by
    have heval : Continuous (fun p : (Y →L[ℝ] ℝ) × Y => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact heval.measurable.comp ((hL.measurable.comp measurable_fst).prodMk hX)
  have hZae (x : A) : (fun ω => Z (x, ω)) =ᵐ[P] hW.cylindricalIntegration (E x) := by
    filter_upwards [hVersion x, hW.ae_apply_cylindricalVectorIntegral (F x) (L x)]
      with ω hω hTest
    change L x (X (x, ω)) = _
    rw [hω]
    exact hTest
  have hInt : Integrable (fun x => I (E x)) ν := I.integrable_comp hEInt
  obtain ⟨hProd, hEq⟩ :=
    integrable_and_ae_integral_eq_integral_Lp_two_of_joint hInt hZ (Eventually.of_forall hZae)
  rw [I.integral_comp_comm hEInt] at hEq
  exact ⟨X, hX, hVersion, hProd, hEq⟩

end TerminalIntegral

section JointCutoffKernel

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

noncomputable local instance jointResponseOperatorGroup : NormedAddCommGroup (Y →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance jointResponseOperatorSpace : NormedSpace ℝ (Y →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private theorem initialCutoffResponseKernel_eq_on_window
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r b : ℝ} (hε : 0 < ε)
    (hr : r ∈ Ioc (0 : ℝ) b) (x y : Torus2) :
    initialCutoffResponseKernel K ρ ε b x r y = rhoEps ρ ε (b - r) • K r y b x := by
  by_cases h : r < b
  · exact ite_eq_left h
  · have he : r = b := le_antisymm hr.2 (le_of_not_gt h)
    unfold initialCutoffResponseKernel
    rw [ite_eq_right h, he, sub_self,
      rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨le_rfl, sq_nonneg ε⟩, zero_smul]

private theorem continuousOn_initialCutoffResponse_joint
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T b : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K) (hbT : b ≤ T)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
      initialCutoffResponseKernel K ρ ε b p.1 p.2.1 p.2.2)
      (Prod.snd ⁻¹' (Prod.fst ⁻¹' Ioc (0 : ℝ) b)) := by
  let X := Fin 2 → ℝ
  let π : X × (ℝ × X) → Torus2 × (ℝ × Torus2) :=
    Prod.map torusProj (Prod.map id torusProj)
  have hπ : IsOpenQuotientMap π :=
    torusProj_isOpenQuotientMap.prodMap (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap)
  let f (p : Torus2 × (ℝ × Torus2)) := initialCutoffResponseKernel K ρ ε b p.1 p.2.1 p.2.2
  let A : Set (X × (ℝ × X)) := (Prod.fst ∘ Prod.snd) ⁻¹' Ioo (0 : ℝ) b
  let B : Set (X × (ℝ × X)) := (Prod.fst ∘ Prod.snd) ⁻¹' Ioi (b - ε ^ 2)
  have hTime : Continuous (Prod.fst ∘ Prod.snd : X × (ℝ × X) → ℝ) :=
    continuous_fst.comp continuous_snd
  have hOpenA : IsOpen A := isOpen_Ioo.preimage hTime
  have hOpenB : IsOpen B := isOpen_Ioi.preimage hTime
  let g (p : X × (ℝ × X)) : ℝ × X × ℝ × X := (p.2.1, p.2.2, b, p.1)
  have hg : Continuous g := hTime.prodMk
    ((continuous_snd.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst))
  have hRaw := hK.1.continuousOn.comp (s := A) hg.continuousOn
    (fun _ hp => ⟨hp.1, hp.2, hbT⟩)
  have hρc : Continuous (fun p : X × (ℝ × X) => rhoEps ρ ε (b - p.2.1)) :=
    (hρ.1.continuous.comp (continuous_const.mul continuous_id)).comp (continuous_const.sub hTime)
  have hA : ContinuousOn (f ∘ π) A := by
    exact (hρc.continuousOn.smul hRaw).congr
      (fun _ hp => ite_eq_left hp.2)
  have hB : ContinuousOn (f ∘ π) B := by
    have hZero : ContinuousOn (fun _ : X × (ℝ × X) => (0 : Y →L[ℝ] Y)) B := continuousOn_const
    refine hZero.congr fun p hp => ?_
    have hpTime : b - ε ^ 2 < p.2.1 := hp
    change (if p.2.1 < b then rhoEps ρ ε (b - p.2.1) • _ else 0) = 0
    by_cases h : p.2.1 < b
    · rw [ite_eq_left h, rhoEps_eq_zero_of_mem_Icc_lag hρ hε
        ⟨sub_nonneg.2 h.le, by linarith⟩, zero_smul]
    · exact ite_eq_right h
  let D : Set (Torus2 × (ℝ × Torus2)) := Prod.snd ⁻¹' (Prod.fst ⁻¹' Ioc (0 : ℝ) b)
  have hCover : π ⁻¹' D ⊆ A ∪ B := by
    intro p hp
    have hpI : p.2.1 ∈ Ioc (0 : ℝ) b := hp
    by_cases hb : p.2.1 < b
    · exact Or.inl ⟨hpI.1, hb⟩
    · exact Or.inr ((sub_lt_self b (sq_pos_of_pos hε)).trans_le (le_of_not_gt hb))
  apply continuousOn_iff_continuous_domRestrict.2
  apply (hπ.restrictPreimage D).continuous_comp_iff.1
  exact continuousOn_iff_continuous_domRestrict.1 ((hA.union_of_isOpen hB hOpenA hOpenB).mono hCover)

end JointCutoffKernel

section CutoffCurvaturePathwise

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

private theorem noisePathIntegral_initialCutoffResponseKernel_eq
    (w : ℝ → TestDual (OneFormVal 𝔤))
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {b r : ℝ} (hr : r ∈ Ioc (0 : ℝ) b) (x : Torus2) :
    noisePathIntegral w (initialCutoffResponseKernel q ρ ε b x) r b =
      noisePathIntegral w (fun s y => rhoEps ρ ε (b - s) • q s y b x) r b := by
  let K := initialCutoffResponseKernel q ρ ε b x
  let J (s : ℝ) (y : Torus2) := rhoEps ρ ε (b - s) • q s y b x
  have h (s : ℝ) (hs : s ∈ Icc r b) : K s = J s :=
    funext (initialCutoffResponseKernel_eq_on_window q hρ hε ⟨hr.1.trans_le hs.1, hs.2⟩ x)
  have hd (s : ℝ) (hs : s ∈ Ioo r b) :
      (fun y => deriv (fun u => K u y) s) = fun y => deriv (fun u => J u y) s := by
    funext y
    have he : (fun u => K u y) =ᶠ[𝓝 s] (fun u => J u y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact congrFun (h u (Ioo_subset_Icc_self hu)) y
    exact he.deriv_eq
  have hi : (∫ s in r..b, pairKernel (w s) (fun y => deriv (fun u => K u y) s)) =
      ∫ s in r..b, pairKernel (w s) (fun y => deriv (fun u => J u y) s) :=
    intervalIntegral.integral_congr_Ioo_of_le hr.2 fun s hs => congrArg (pairKernel (w s)) (hd s hs)
  change noisePathIntegral w K r b = noisePathIntegral w J r b
  unfold noisePathIntegral
  rw [h b ⟨hr.2, le_rfl⟩, h r ⟨le_rfl, hr.2⟩, hi]

private theorem ae_tendsto_cutoffCurvatureResponse_of_initialInputs
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hW : IsCylindricalWiener 𝓕 P W) (x : Torus2)
    (F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) → cylindricalIntervalClosure (OneFormVal 𝔤))
    (hF : ∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) j 0 b) :
    Filter.Eventually (fun ω => Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ε ((b : ℝ) - s) • q s y b x) r b) (𝓝[>] (0 : ℝ))
      (𝓝 (hW.cylindricalVectorIntegral F ω))) (MeasureTheory.ae P) := by
  let J := initialCutoffResponseKernel q ρ ε b x
  have hS := kernelSmoothOnPositiveTails_initialCutoffResponse hq hρ hε hbT x
  obtain ⟨C, hC⟩ := hI.exists_norm_rhoEps_smul_curvatureKernel_le hκ hbT hq hρ hε
  have hBound (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖J r y‖ ≤ (C : ℝ) * r ^ (-(0 : ℝ)) := by
    have hJ : J r y = rhoEps ρ ε ((b : ℝ) - r) • q r y b x :=
      initialCutoffResponseKernel_eq_on_window q hρ hε hr x y
    rw [hJ, neg_zero, Real.rpow_zero, mul_one]
    exact hC r hr y x
  let hLp j := memLp_cylindricalKernelInitialRow_of_power hb hS j (γ := 0) le_rfl
    (by norm_num) C hBound
  obtain ⟨_, _, _, _, _, hV⟩ := hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power
    hb hS (γ := 0) le_rfl (by norm_num) C hBound
  have hEq (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      cylindricalKernelRowOn J j 0 b =
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) j 0 b := by
    funext z
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)
    · have hJ : J z.1 z.2 = rhoEps ρ ε ((b : ℝ) - z.1) • q z.1 z.2 b x :=
        initialCutoffResponseKernel_eq_on_window q hρ hε hz x z.2
      simp only [cylindricalKernelRowOn, indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz), cylindricalKernelRow_eq_adjoint,
        hJ]
    · simp only [cylindricalKernelRowOn, indicator_of_notMem
        (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz)]
  have hInputs : F = fun j => cylindricalKernelInitialInput hb hS (hLp j) := by
    funext j
    apply Subtype.ext
    apply Lp.ext
    refine (hF j).trans ?_
    rw [← hEq j]
    exact (hLp j).coeFn_toLp.symm
  filter_upwards [hV] with ω hω
  have he : (fun r => noisePathIntegral (W ω) J r b) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r => noisePathIntegral (W ω) (fun s y => rhoEps ρ ε ((b : ℝ) - s) • q s y b x) r b) := by
    filter_upwards [Ioc_mem_nhdsGT (NNReal.coe_pos.mpr hb)] with r hr
    exact noisePathIntegral_initialCutoffResponseKernel_eq (W ω) q hρ hε hr x
  rw [hInputs]
  exact hω.2.congr' he

end CutoffCurvaturePathwise

section TerminalCurvature

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

noncomputable local instance terminalResponseOperatorGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance terminalResponseOperatorSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- A spatial test of the actual cutoff response is the same Wiener
integral of the adjoint kernel integrated against the test. -/
theorem IsInitialClassFlow.exists_tested_cutoffCurvatureResponse_sameWiener
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hW : IsCylindricalWiener 𝓕 P W) (φ : C(Torus2, OneFormVal 𝔤)) :
    ∃ (F : Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤))
      (G : cylindricalIntervalClosure (OneFormVal 𝔤)) (X : Torus2 × Ω → OneFormVal 𝔤),
      Measurable X ∧
      (∀ x, (fun ω => X (x, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F x)) ∧
      (∀ x, Filter.Eventually (fun ω => Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => rhoEps ρ ε ((b : ℝ) - s) • q s y b x) r b) (𝓝[>] (0 : ℝ))
        (𝓝 (X (x, ω)))) (MeasureTheory.ae P)) ∧
      (∀ x j, (F x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) j 0 b) ∧
      Integrable (fun p : Torus2 × Ω => inner ℝ (φ p.1) (X p)) (volume.prod P) ∧
      (fun ω => ∫ x, inner ℝ (φ x) (X (x, ω))) =ᵐ[P] (hW.cylindricalIntegration G : Ω → ℝ) ∧
      (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
          ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x)) := by
  classical
  let Y := OneFormVal 𝔤
  let μ : Measure (ℝ × Torus2) := volume
  let ν : Measure Torus2 := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
  let J := initialCutoffResponseKernel q ρ ε b
  obtain ⟨F, hF, hFRep⟩ :=
    hI.exists_continuous_cutoffCurvatureResponse_initialInputs hκ hb hbT hq hρ hε
  let L (x : Torus2) : Y →L[ℝ] ℝ := innerSL ℝ (φ x)
  have hL : Continuous L := (innerSL ℝ).continuous.comp φ.continuous
  let E (x : Torus2) := cylindricalVectorTest (F x) (L x)
  have hE : Continuous E := by
    unfold E cylindricalVectorTest
    exact continuous_finsetSum Finset.univ (fun j _ =>
      (hL.clm_apply continuous_const).smul (hF j))
  have hEInt : Integrable E ν := hE.integrable_of_hasCompactSupport (.of_compactSpace _)
  let G : cylindricalIntervalClosure Y := ∫ x, E x ∂ν
  obtain ⟨X, hX, hXRep, hTestInt, hTest⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_terminalTest (ν := ν) F hF L hL
  have hPath (x : Torus2) : Filter.Eventually (fun ω => Tendsto
      (fun r => noisePathIntegral (W ω) (fun s y => rhoEps ρ ε ((b : ℝ) - s) • q s y b x) r b)
      (𝓝[>] (0 : ℝ)) (𝓝 (X (x, ω)))) (MeasureTheory.ae P) := by
    filter_upwards [hXRep x,
      ae_tendsto_cutoffCurvatureResponse_of_initialInputs hI hκ hb hbT hq hρ hε hW x (F x)
        (hFRep x)] with ω hω hlim
    change X (x, ω) = _ at hω
    rw [hω]
    exact hlim
  refine ⟨F, G, X, hX, hXRep, hPath, hFRep, hTestInt, hTest, ?_⟩
  let R (p : Torus2 × (ℝ × Torus2)) :=
    D.indicator (fun z => (J p.1 z.1 z.2).adjoint (φ p.1)) p.2
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hJCont := continuousOn_initialCutoffResponse_joint hq hbT hρ hε
  have hRcont : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) =>
      (J p.1 p.2.1 p.2.2).adjoint (φ p.1)) (Prod.snd ⁻¹' D) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hJCont).clm_apply
      (φ.continuous.comp continuous_fst).continuousOn
  have hRmeas : Measurable R :=
    hRcont.measurable_piecewise continuousOn_const (hD.preimage measurable_snd)
  obtain ⟨M, hM⟩ := hI.exists_norm_rhoEps_smul_curvatureKernel_le hκ hbT hq hρ hε
  have hFin : (ν.prod μ) (univ ×ˢ D) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (volume_window_ne_top b)
  have hR0 (p : Torus2 × (ℝ × Torus2)) (hp : p.2 ∉ D) : R p = 0 := indicator_of_notMem hp _
  have hRBound (p : Torus2 × (ℝ × Torus2)) : ‖R p‖ ≤ (M : ℝ) * ‖φ‖ := by
    by_cases hp : p.2 ∈ D
    · have hr : p.2.1 ∈ Ioc (0 : ℝ) (b : ℝ) := hp
      rw [show R p = (J p.1 p.2.1 p.2.2).adjoint (φ p.1) from indicator_of_mem hp _]
      refine ((J p.1 p.2.1 p.2.2).adjoint.le_opNorm _).trans ?_
      have hRaw : J p.1 p.2.1 p.2.2 = rhoEps ρ ε ((b : ℝ) - p.2.1) • q p.2.1 p.2.2 b p.1 :=
        initialCutoffResponseKernel_eq_on_window q hρ hε hr p.1 p.2.2
      rw [ContinuousLinearMap.adjoint.norm_map, hRaw]
      exact mul_le_mul (hM p.2.1 hr p.2.2 p.1) (φ.norm_coe_le_norm p.1)
        (norm_nonneg _) M.coe_nonneg
    · rw [hR0 p hp, norm_zero]
      exact mul_nonneg M.coe_nonneg (norm_nonneg _)
  have hRInt : Integrable R (ν.prod μ) := by
    have hInside := (integrableOn_const (C := (M : ℝ) * ‖φ‖) hFin).mono'
      (hRmeas.aestronglyMeasurable (μ := (ν.prod μ).restrict (univ ×ˢ D))) (ae_of_all _ hRBound)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hInside
      (fun p hp => hR0 p (fun hz => hp ⟨mem_univ _, hz⟩))
  have hERep (x : Torus2) : (fun z => R (x, z)) =ᵐ[μ] (E x : Lp Y 2 μ) := by
    have hRaw : (fun z => R (x, z)) =
        D.indicator (fun z => (rhoEps ρ ε ((b : ℝ) - z.1) • q z.1 z.2 b x).adjoint (φ x)) := by
      funext z
      by_cases hz : z ∈ D
      · have hr : z.1 ∈ Ioc (0 : ℝ) (b : ℝ) := hz
        have hJ : J x z.1 z.2 =
            rhoEps ρ ε ((b : ℝ) - z.1) • q z.1 z.2 b x :=
          initialCutoffResponseKernel_eq_on_window q hρ hε hr x z.2
        simp only [R, indicator_of_mem hz, hJ]
      · simp only [R, indicator_of_notMem hz]
    rw [hRaw]
    exact (ae_cylindricalVectorTest_eq_adjoint
      (fun r y => rhoEps ρ ε ((b : ℝ) - r) • q r y b x) 0 b (F x) (φ x) (hFRep x)).symm
  refine (ae_integral_cylindricalIntervalClosure hEInt hRInt (Eventually.of_forall hERep)).trans
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ D
  · have hr : z.1 ∈ Ioc (0 : ℝ) (b : ℝ) := hz
    change (∫ x, R (x, z) ∂ν) = (D.indicator _) z
    rw [indicator_of_mem hz, ← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have hJ : J x z.1 z.2 = rhoEps ρ ε ((b : ℝ) - z.1) • q z.1 z.2 b x :=
      initialCutoffResponseKernel_eq_on_window q hρ hε hr x z.2
    simp only [R, indicator_of_mem hz, hJ, map_smulₛₗ, starRingEnd_apply, star_trivial, smul_apply]
  · change (∫ x, R (x, z) ∂ν) = (D.indicator _) z
    simp only [R, indicator_of_notMem hz, integral_zero]

end TerminalCurvature

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Testing the terminal variable removes the short-lag norm singularity in
the adjoint row. The bound uses the spatial mass of the Gaussian envelope. -/
theorem norm_integral_adjoint_covariantHeatKernel_apply_le
    {τ G : ℝ} (hτ : 0 < τ) (hG : 0 ≤ G) (y : Torus2)
    (K : Torus2 → E →L[ℝ] E) (φ : C(Torus2, E))
    (hK : ∀ x, ‖K x‖ ≤ G * torusHeatKernel τ (x - y)) :
    ‖∫ x : Torus2, (K x).adjoint (φ x)‖ ≤ G * ‖φ‖ := by
  let d : ℝ := G * ‖φ‖
  have hCont : Continuous (fun x : Torus2 => d * torusHeatKernel τ (x - y)) :=
    continuous_const.mul ((continuous_torusHeatKernel hτ).comp (continuous_id.sub continuous_const))
  have hBound (x : Torus2) : ‖(K x).adjoint (φ x)‖ ≤ d * torusHeatKernel τ (x - y) := by
    have hHeat : 0 ≤ torusHeatKernel τ (x - y) := (torusHeatKernel_pos hτ _).le
    calc
      _ ≤ ‖(K x).adjoint‖ * ‖φ x‖ := (K x).adjoint.le_opNorm _
      _ = ‖K x‖ * ‖φ x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ (G * torusHeatKernel τ (x - y)) * ‖φ‖ :=
        mul_le_mul (hK x) (φ.norm_coe_le_norm x) (norm_nonneg _) (mul_nonneg hG hHeat)
      _ = _ := by rw [mul_right_comm]
  calc
    _ ≤ ∫ x : Torus2, d * torusHeatKernel τ (x - y) :=
      norm_integral_le_of_norm_le (hCont.integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall hBound)
    _ = _ := by
      simp only [sub_eq_add_neg]
      rw [integral_const_mul, integral_add_right_eq_self (torusHeatKernel τ) (-y),
        integral_torusHeatKernel hτ, mul_one]


section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual initial-class curvature kernel has a uniform bound after
testing its terminal spatial variable. -/
private theorem IsInitialClassFlow.exists_norm_integral_adjoint_curvatureKernel_test_le
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1) (hbT : b ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) b, ∀ (y : Torus2)
        (φ : C(Torus2, OneFormVal 𝔤)),
      ‖∫ x : Torus2, (q r y b x).adjoint (φ x)‖ ≤ M * ‖φ‖ := by
  obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
  let M := (C : ℝ) * b ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2)
  let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * M)
  have hG : 0 ≤ G := Real.exp_nonneg _
  refine ⟨G, hG, fun r hr y φ => ?_⟩
  have hGrowth : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ s in r..b, ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖)) ≤ G :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hC r b hr.1.le hr.2.le hbT) (by positivity))
  have hLag : 0 < b - r := sub_pos.2 hr.2
  refine norm_integral_adjoint_covariantHeatKernel_apply_le hLag hG y (fun x => q r y b x) φ
    fun x => ?_
  exact (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
    S hI.1.2.1 hq hr.1 hr.2 hbT y x).trans
      (mul_le_mul_of_nonneg_right hGrowth (torusHeatKernel_pos hLag _).le)


end

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uncut spatially tested row: `∫ x, (q r y b x)† (φ x)` on `r ∈ (0,b)`, `0` elsewhere. -/
@[expose] noncomputable def covariantSpatialTestedRow
    (q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (b : ℝ)
    (φ : Torus2 → E) : ℝ × Torus2 → E :=
  (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)).indicator
    fun p => ∫ x, (q p.1 p.2 b x).adjoint (φ x)

/-- Uncut spatially tested row for the curvature carrier. -/
@[expose] noncomputable def spatialTestedRow
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E) (b : ℝ)
    (φ : Torus2 → OneFormVal E) : ℝ × Torus2 → OneFormVal E :=
  (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)).indicator
    fun p => ∫ x, (q p.1 p.2 b x).adjoint (φ x)

private theorem continuous_kernel_slab
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {T b : ℝ} (hbT : b ≤ T)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
      {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}) :
    Continuous (fun p : Ioo (0 : ℝ) b × Torus2 × Torus2 => q p.1 p.2.1 b p.2.2) := by
  apply (IsOpenQuotientMap.id.prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  have hc : Continuous
      (fun p : Ioo (0 : ℝ) b × (Fin 2 → ℝ) × (Fin 2 → ℝ) => ((p.1 : ℝ), p.2.1, b, p.2.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  exact hq.continuousOn.comp_continuous hc (fun p => ⟨p.1.2.1, p.1.2.2, hbT⟩)

private theorem continuous_testedRow_subtype
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {T b : ℝ} (hbT : b ≤ T)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
      {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T})
    {φ : Torus2 → E} (hφ : Continuous φ) :
    Continuous (fun p : Ioo (0 : ℝ) b × Torus2 => ∫ x, (q p.1 p.2 b x).adjoint (φ x)) := by
  have hK := continuous_kernel_slab hbT hq
  have hK' : Continuous (fun z : (Ioo (0 : ℝ) b × Torus2) × Torus2 =>
      q z.1.1 z.1.2 b z.2) :=
    hK.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hint : Continuous (fun z : (Ioo (0 : ℝ) b × Torus2) × Torus2 =>
      (q z.1.1 z.1.2 b z.2).adjoint (φ z.2)) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hK').clm_apply
      (hφ.comp continuous_snd)
  let : LocallyCompactSpace (Ioo (0 : ℝ) b) := isOpen_Ioo.locallyCompactSpace
  have := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (f := fun (p : Ioo (0 : ℝ) b × Torus2) x =>
      (q p.1 p.2 b x).adjoint (φ x)) hint isCompact_univ
  simpa only [setIntegral_univ] using this

/-- A bounded spatially tested row belongs to quadratic mean on the finite source slab. -/
theorem memLp_two_covariantSpatialTestedRow
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {T b : ℝ} (hbT : b ≤ T)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
      {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T})
    {φ : Torus2 → E} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ r ∈ Ioo (0 : ℝ) b, ∀ y, ‖∫ x, (q r y b x).adjoint (φ x)‖ ≤ C) :
    MemLp (covariantSpatialTestedRow q b φ) 2 (volume : Measure (ℝ × Torus2)) := by
  set U : Set (ℝ × Torus2) := Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) with hUdef
  have hU : MeasurableSet U := measurableSet_Ioo.prod MeasurableSet.univ
  have hcont : ContinuousOn (fun p : ℝ × Torus2 => ∫ x, (q p.1 p.2 b x).adjoint (φ x)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_testedRow_subtype hbT hq hφ).comp
      (f := fun p : U => ((⟨p.1.1, (mem_prod.1 p.2).1⟩ : Ioo (0 : ℝ) b), p.1.2))
      ((continuous_subtype_val.fst.subtype_mk _).prodMk (continuous_subtype_val.snd))
  unfold covariantSpatialTestedRow
  rw [← hUdef, memLp_indicator_iff_restrict hU.nullMeasurableSet]
  haveI : IsFiniteMeasure ((volume : Measure (ℝ × Torus2)).restrict U) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hUdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine MemLp.of_bound (hcont.aestronglyMeasurable hU) C ?_
  filter_upwards [ae_restrict_mem hU] with p hp using hC p.1 hp.1 p.2

private theorem integrable_adjoint_kernel_test
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E} {T b : ℝ} (hbT : b ≤ T)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
      {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T})
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) b) (y : Torus2)
    {φ : Torus2 → OneFormVal E} (hφ : Continuous φ) :
    Integrable (fun x => (q r y b x).adjoint (φ x)) (volume : Measure Torus2) := by
  have hK : Continuous (fun x : Torus2 => q r y b x) :=
    (continuous_kernel_slab hbT hq).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
        Continuous fun x : Torus2 => ((⟨r, hr⟩ : Ioo (0 : ℝ) b), y, x))
  have hc : Continuous (fun x : Torus2 => (q r y b x).adjoint (φ x)) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hK).clm_apply hφ
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem spatialTestedRow_add
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E} {T b : ℝ} (hbT : b ≤ T)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
      {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T})
    {φ ψ : Torus2 → OneFormVal E} (hφ : Continuous φ) (hψ : Continuous ψ) :
    spatialTestedRow q b (φ + ψ) = spatialTestedRow q b φ + spatialTestedRow q b ψ := by
  funext z
  by_cases hz : z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)
  · simp only [spatialTestedRow, Pi.add_apply, indicator_of_mem hz, map_add]
    exact integral_add (integrable_adjoint_kernel_test hbT hq hz.1 z.2 hφ)
      (integrable_adjoint_kernel_test hbT hq hz.1 z.2 hψ)
  · simp only [spatialTestedRow, Pi.add_apply, indicator_of_notMem hz, add_zero]

private theorem spatialTestedRow_smul
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E) (b a : ℝ)
    (φ : Torus2 → OneFormVal E) :
    spatialTestedRow q b (a • φ) = a • spatialTestedRow q b φ := by
  funext z
  by_cases hz : z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)
  · simp only [spatialTestedRow, Pi.smul_apply, indicator_of_mem hz, map_smul, integral_smul]
  · simp only [spatialTestedRow, Pi.smul_apply, indicator_of_notMem hz, smul_zero]

/-- `L²` norm of the uncut tested row from a uniform pointwise bound on `(0,b)`. -/
private theorem norm_toLp_spatialTestedRow_le
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E} {b : ℝ}
    {φ : Torus2 → OneFormVal E} {M : ℝ} (hM0 : 0 ≤ M)
    (hrow : MemLp (spatialTestedRow q b φ) 2 (volume : Measure (ℝ × Torus2)))
    (hM : ∀ r ∈ Ioo (0 : ℝ) b, ∀ y, ‖∫ x, (q r y b x).adjoint (φ x)‖ ≤ M) :
    ‖hrow.toLp (spatialTestedRow q b φ)‖ ≤
      M * Real.sqrt ((volume : Measure (ℝ × Torus2)).real
        (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2))) := by
  have hU : MeasurableSet (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hfin : (volume : Measure (ℝ × Torus2)) (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hInd : Integrable ((Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)).indicator fun _ => M ^ 2)
      (volume : Measure (ℝ × Torus2)) :=
    (integrableOn_const hfin).integrable_indicator hU
  have hpt (z : ℝ × Torus2) : ‖spatialTestedRow q b φ z‖ ^ 2 ≤
      (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)).indicator (fun _ => M ^ 2) z := by
    by_cases hz : z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)
    · have h1 : spatialTestedRow q b φ z = ∫ x, (q z.1 z.2 b x).adjoint (φ x) := by
        rw [spatialTestedRow, indicator_of_mem hz]
      rw [h1, indicator_of_mem hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM z.1 hz.1 z.2) 2
    · have h0 : spatialTestedRow q b φ z = 0 := by
        rw [spatialTestedRow, indicator_of_notMem hz]
      rw [h0, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg M) _
  have hsq : ‖hrow.toLp (spatialTestedRow q b φ)‖ ^ 2 ≤
      M ^ 2 * (volume : Measure (ℝ × Torus2)).real (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)) := by
    have he : ‖hrow.toLp (spatialTestedRow q b φ)‖ ^ 2 =
        ∫ z, ‖spatialTestedRow q b φ z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
      exact integral_congr_ae
        (hrow.coeFn_toLp.mono fun _ hz => congrArg (fun y : OneFormVal E => ‖y‖ ^ 2) hz)
    rw [he]
    calc
      _ ≤ ∫ z, (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2)).indicator (fun _ => M ^ 2) z :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hInd
          (Eventually.of_forall hpt)
      _ = _ := by rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_comm]
  calc
    ‖hrow.toLp (spatialTestedRow q b φ)‖ =
        Real.sqrt (‖hrow.toLp (spatialTestedRow q b φ)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (M ^ 2 * (volume : Measure (ℝ × Torus2)).real
          (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2))) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]

end

section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem abs_rhoEps_sub_one_le_of_nonneg
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) :
    |rhoEps ρ ε u - 1| ≤ 1 := by
  have hr : rhoEps ρ ε u ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (mul_nonneg (zpow_nonneg hε _) hu)
  exact abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- Once terminal testing gives a bounded row, the linear response cutoff
error is square-integrable over a terminal interval of length (2ε^2). -/
theorem integral_sq_norm_testedLinearCutoff_sub_one_le
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (b : ℝ≥0) (J : ℝ × Torus2 → Y)
    (hJ : ∀ z : ℝ × Torus2, z.1 ∈ Ioc (0 : ℝ) (b : ℝ) → ‖J z‖ ≤ M) :
    (∫ z, ‖cylindricalTimeWindow b
      (fun p => (rhoEps ρ ε ((b : ℝ) - p.1) - 1) • J p) z‖ ^ 2) ≤
        M ^ 2 * (2 * ε ^ 2 * (volume : Measure Torus2).real univ) := by
  let B : Set (ℝ × Torus2) := Ioc ((b : ℝ) - 2 * ε ^ 2) (b : ℝ) ×ˢ univ
  let μ : Measure (ℝ × Torus2) := volume
  have hB : MeasurableSet B := measurableSet_Ioc.prod .univ
  have hVol : μ B = ENNReal.ofReal (2 * ε ^ 2) * (volume : Measure Torus2) univ := by
    change (volume : Measure (ℝ × Torus2)) (Ioc ((b : ℝ) - 2 * ε ^ 2) (b : ℝ) ×ˢ univ) = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]
  have hFinite : μ B ≠ ∞ := by
    rw [hVol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hInd : Integrable (B.indicator (fun _ => M ^ 2)) μ :=
    (integrableOn_const hFinite).integrable_indicator hB
  let F := cylindricalTimeWindow b
    (fun p => (rhoEps ρ ε ((b : ℝ) - p.1) - 1) • J p)
  have hBound (z : ℝ × Torus2) : ‖F z‖ ^ 2 ≤ B.indicator (fun _ => M ^ 2) z := by
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)
    · have hz' : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) := hz
      rw [show F z = _ from Set.indicator_of_mem hz' _]
      by_cases hLag : 2 * ε ^ 2 ≤ (b : ℝ) - z.1
      · rw [rhoEps_eq_one_of_two_sq_le_lag hρ hε hLag, sub_self, zero_smul, norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg M) _
      · have hMem : z ∈ B := ⟨⟨by linarith [lt_of_not_ge hLag], hz.2⟩, mem_univ _⟩
        rw [indicator_of_mem hMem]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_rhoEps_sub_one_le_of_nonneg hρ hε.le (sub_nonneg.mpr hz.2))
          (hJ z hz) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    · have hz' : z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) := hz
      rw [show F z = 0 from Set.indicator_of_notMem hz' _, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg M) _
  change (∫ z, ‖F z‖ ^ 2 ∂μ) ≤ _
  calc
    _ ≤ ∫ z, B.indicator (fun _ => M ^ 2) z ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hInd
        (Eventually.of_forall hBound)
    _ = _ := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, Measure.real, hVol,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (sq_nonneg ε))]
      unfold Measure.real
      ring

end

section

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

/-- Generic final convergence step: closed inputs `G ε` whose a.e. representatives `cut ε`
are `L²`-close to `row` (error `≤ C ε²`) have `row` in the closed step domain, and their
Wiener integrals converge in squared `L²(P)` to that of `row`, with the explicit rate. -/
theorem IsCylindricalWiener.exists_closure_input_tendsto_of_sq_error
    (hW : IsCylindricalWiener 𝓕 P W)
    {row : ℝ × Torus2 → Y} (hrow : MemLp row 2 (volume : Measure (ℝ × Torus2)))
    {cut : ℝ → ℝ × Torus2 → Y} (G : ℝ → cylindricalIntervalClosure Y) (C : ℝ)
    (hGcut : ∀ ε, 0 < ε →
      ((G ε : Lp Y 2 (volume : Measure (ℝ × Torus2))) : ℝ × Torus2 → Y) =ᵐ[volume] cut ε)
    (hest : ∀ ε, 0 < ε → ∫ z, ‖cut ε z - row z‖ ^ 2 ≤ C * ε ^ 2) :
    ∃ J : cylindricalIntervalClosure Y,
      (J : Lp Y 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp row ∧
      (∀ ε, 0 < ε →
        ‖hW.cylindricalIntegration (G ε) - hW.cylindricalIntegration J‖ ^ 2 ≤ C * ε ^ 2) ∧
      Tendsto (fun ε => ‖hW.cylindricalIntegration (G ε) - hW.cylindricalIntegration J‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set f : Lp Y 2 (volume : Measure (ℝ × Torus2)) := hrow.toLp row with hf
  have hC : 0 ≤ C := by
    have := (integral_nonneg fun z => sq_nonneg ‖cut 1 z - row z‖).trans (hest 1 one_pos)
    simpa using this
  -- squared Lp distance equals the integral error
  have hnorm : ∀ ε, 0 < ε →
      ‖((G ε : Lp Y 2 (volume : Measure (ℝ × Torus2))) - f)‖ ^ 2 ≤ C * ε ^ 2 := by
    intro ε hε
    have hd : ((((G ε : Lp Y 2 (volume : Measure (ℝ × Torus2))) - f : Lp Y 2 _)) :
        ℝ × Torus2 → Y) =ᵐ[volume] fun z => cut ε z - row z := by
      filter_upwards [Lp.coeFn_sub (G ε : Lp Y 2 (volume : Measure (ℝ × Torus2))) f,
        hGcut ε hε, hrow.coeFn_toLp] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have : ‖((G ε : Lp Y 2 (volume : Measure (ℝ × Torus2))) - f)‖ ^ 2 =
        ∫ z, ‖cut ε z - row z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
      exact integral_congr_ae (hd.mono fun _ hz => congrArg (fun y : Y => ‖y‖ ^ 2) hz)
    exact this ▸ hest ε hε
  -- linear rate for the norm itself
  have hlin : ∀ ε, 0 < ε →
      ‖((G ε : Lp Y 2 (volume : Measure (ℝ × Torus2))) - f)‖ ≤ Real.sqrt C * ε := by
    intro ε hε
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hC]
    exact hnorm ε hε
  have hlim : Tendsto (fun ε => (G ε : Lp Y 2 (volume : Measure (ℝ × Torus2))))
      (𝓝[>] (0 : ℝ)) (𝓝 f) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (eventually_nhdsWithin_of_forall fun ε hε => hlin ε hε) ?_)
    have : Tendsto (fun ε : ℝ => Real.sqrt C * ε) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => Real.sqrt C * ε) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hc.tendsto (0 : ℝ)
    exact this.mono_left nhdsWithin_le_nhds
  have hclosed : IsClosed
      ((cylindricalIntervalClosure Y) : Set (Lp Y 2 (volume : Measure (ℝ × Torus2)))) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure
  have hmem : f ∈ cylindricalIntervalClosure Y :=
    hclosed.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε _ => (G ε).property)
  let J : cylindricalIntervalClosure Y := ⟨f, hmem⟩
  have hRate (ε : ℝ) (hε : 0 < ε) :
      ‖hW.cylindricalIntegration (G ε) - hW.cylindricalIntegration J‖ ^ 2 ≤ C * ε ^ 2 := by
    rw [← map_sub, LinearIsometry.norm_map]
    exact hnorm ε hε
  refine ⟨J, rfl, hRate, ?_⟩
  have hc : Continuous (fun ε : ℝ => C * ε ^ 2) := continuous_const.mul (continuous_pow 2)
  have h0 : Tendsto (fun ε : ℝ => C * ε ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hc.tendsto (0 : ℝ)
  exact squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    (eventually_nhdsWithin_of_forall fun ε hε => hRate ε hε) (h0.mono_left nhdsWithin_le_nhds)

end

section ClosureLinearRows

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Additive and homogeneous almost-everywhere rows give a linear map into
the closed input submodule. -/
private noncomputable def closureLinearMapOfAERows (F : X → cylindricalIntervalClosure Y)
    (R : X → ℝ × Torus2 → Y)
    (hF : ∀ x, ((F x : Lp Y 2 (volume : Measure (ℝ × Torus2))) : ℝ × Torus2 → Y)
      =ᵐ[volume] R x)
    (hadd : ∀ x x', R (x + x') = R x + R x') (hsmul : ∀ (a : ℝ) x, R (a • x) = a • R x) :
    X →ₗ[ℝ] cylindricalIntervalClosure Y where
  toFun := F
  map_add' x x' := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hF (x + x'), hF x, hF x',
      Lp.coeFn_add (F x : Lp Y 2 (volume : Measure (ℝ × Torus2)))
        (F x' : Lp Y 2 (volume : Measure (ℝ × Torus2)))] with z h h₁ h₂ h₃
    rw [Submodule.coe_add, h₃, Pi.add_apply, h, h₁, h₂, hadd, Pi.add_apply]
  map_smul' a x := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hF (a • x), hF x,
      Lp.coeFn_smul a (F x : Lp Y 2 (volume : Measure (ℝ × Torus2)))] with z h h₁ h₂
    rw [RingHom.id_apply, Submodule.coe_smul, h₂, Pi.smul_apply, h, h₁, hsmul, Pi.smul_apply]

end ClosureLinearRows

section CutoffConvergence

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The difference of the actual cutoff row and the uncut tested row is
the same uncut row multiplied by the difference of cutoff weights. -/
theorem cutoffTestedRow_sub_covariantSpatialTestedRow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) (b : ℝ≥0)
    (q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (φ : Torus2 → E) :
    (fun z => cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
        ∫ x, (q z.1 z.2 b x).adjoint (φ x)) z - covariantSpatialTestedRow q b φ z) =
      cylindricalTimeWindow b
        (fun p => (rhoEps ρ ε ((b : ℝ) - p.1) - 1) • covariantSpatialTestedRow q b φ p) := by
  funext z
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) b
  · have hw : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) := hz
    by_cases hlt : z.1 < b
    · have hm : z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) := ⟨⟨hz.1, hlt⟩, mem_univ _⟩
      simp only [cylindricalTimeWindow, covariantSpatialTestedRow, indicator_of_mem hw,
        indicator_of_mem hm, sub_smul, one_smul]
    · have hm : z ∉ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) := fun h => hlt h.1.2
      have he : (b : ℝ) - z.1 = 0 := by linarith [hz.2, not_lt.1 hlt]
      simp only [cylindricalTimeWindow, covariantSpatialTestedRow, indicator_of_mem hw,
        indicator_of_notMem hm, smul_zero, sub_zero, he,
        rhoEps_eq_zero_of_mem_Icc_lag hρ hε ⟨le_rfl, sq_nonneg ε⟩, zero_smul]
  · have hw : z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) := hz
    have hm : z ∉ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) := fun h => hz ⟨h.1.1, h.1.2.le⟩
    simp only [cylindricalTimeWindow, covariantSpatialTestedRow, indicator_of_notMem hw,
      indicator_of_notMem hm, sub_zero]

private theorem cutoffTestedRow_sub_spatialTestedRow
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) (b : ℝ≥0)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (φ : Torus2 → OneFormVal 𝔤) :
    (fun z => cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
        ∫ x, (q z.1 z.2 b x).adjoint (φ x)) z - spatialTestedRow q b φ z) =
      cylindricalTimeWindow b
        (fun p => (rhoEps ρ ε ((b : ℝ) - p.1) - 1) • spatialTestedRow q b φ p) :=
  cutoffTestedRow_sub_covariantSpatialTestedRow hρ hε b q φ

/-- The squared same-Wiener cutoff error is bounded uniformly over terminal
tests by a constant times the squared supremum norm of the test. -/
theorem IsInitialClassFlow.exists_testedCutoffCurvatureResponse_uniform_tendsto
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : C(Torus2, OneFormVal 𝔤),
      ∃ (hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)))
        (G : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤))
        (J : cylindricalIntervalClosure (OneFormVal 𝔤)),
        (∀ ε, 0 < ε → (G ε : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
            ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x))) ∧
        (J : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
        (∀ ε, 0 < ε →
          ‖hW.cylindricalIntegration (G ε) - hW.cylindricalIntegration J‖ ^ 2 ≤ C * ‖φ‖ ^ 2 * ε ^ 2) ∧
        Tendsto (fun ε => ‖hW.cylindricalIntegration (G ε) - hW.cylindricalIntegration J‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨K, hK0, hK⟩ := hI.exists_norm_integral_adjoint_curvatureKernel_test_le hκ hbT hq
  let C : ℝ := K ^ 2 * (2 * (volume : Measure Torus2).real univ)
  refine ⟨C, by positivity, ?_⟩
  intro φ
  let M := K * ‖φ‖
  have hM0 : 0 ≤ M := mul_nonneg hK0 (norm_nonneg _)
  have hM (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (b : ℝ)) (y : Torus2) :
      ‖∫ x : Torus2, (q r y b x).adjoint (φ x)‖ ≤ M := hK r hr y φ
  have hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)) :=
    memLp_two_covariantSpatialTestedRow hbT hq.1 φ.continuous hM
  have hex : ∀ ε, 0 < ε → ∃ g : cylindricalIntervalClosure (OneFormVal 𝔤),
      (g : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
          ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x)) := fun ε hε => by
    obtain ⟨_, g, _, _, _, _, _, _, _, hg⟩ :=
      hI.exists_tested_cutoffCurvatureResponse_sameWiener hκ hb hbT hq hρ hε hW φ
    exact ⟨g, hg⟩
  choose! G hG using hex
  have hJ (z : ℝ × Torus2) (hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)) :
      ‖spatialTestedRow q b φ z‖ ≤ M := by
    by_cases hlt : z.1 < b
    · simp only [spatialTestedRow, indicator_of_mem
        (show z ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) from ⟨⟨hz.1, hlt⟩, mem_univ _⟩)]
      exact hM z.1 ⟨hz.1, hlt⟩ z.2
    · have hm : z ∉ Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2) := fun h => hlt h.1.2
      rw [spatialTestedRow, indicator_of_notMem hm, norm_zero]
      exact hM0
  have hest (ε : ℝ) (hε : 0 < ε) : ∫ z, ‖cylindricalTimeWindow b (fun z =>
      rhoEps ρ ε ((b : ℝ) - z.1) • ∫ x, (q z.1 z.2 b x).adjoint (φ x)) z -
        spatialTestedRow q b φ z‖ ^ 2 ≤ C * ‖φ‖ ^ 2 * ε ^ 2 := by
    have h := integral_sq_norm_testedLinearCutoff_sub_one_le hρ hε hM0 b
      (spatialTestedRow q b φ) hJ
    rw [← cutoffTestedRow_sub_spatialTestedRow hρ hε b q φ] at h
    exact h.trans_eq (by dsimp only [C, M]; ring)
  obtain ⟨J, hJrow, hRate, hlim⟩ :=
    hW.exists_closure_input_tendsto_of_sq_error hrow G (C * ‖φ‖ ^ 2) hG hest
  exact ⟨hrow, G, J, hG, hJrow, hRate, hlim⟩

/-- Spatially tested cutoff curvature responses converge in the same Wiener
space to the integral of the uncut row, with squared error of order `ε²`. -/
theorem IsInitialClassFlow.exists_testedCutoffCurvatureResponse_tendsto
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (φ : C(Torus2, OneFormVal 𝔤)) :
    ∃ (hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)))
      (G : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤)) (C : ℝ)
      (J : cylindricalIntervalClosure (OneFormVal 𝔤)),
      (∀ ε, 0 < ε → (G ε : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
          ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x))) ∧
      (J : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
      (∀ ε, 0 < ε →
        ‖hW.cylindricalIntegration (G ε) - hW.cylindricalIntegration J‖ ^ 2 ≤ C * ε ^ 2) ∧
      Tendsto (fun ε => ‖hW.cylindricalIntegration (G ε) - hW.cylindricalIntegration J‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ :=
    hI.exists_testedCutoffCurvatureResponse_uniform_tendsto hκ hb hbT hq hρ hW
  obtain ⟨hrow, G, J, hG, hJ, hRate, hlim⟩ := hC φ
  exact ⟨hrow, G, C * ‖φ‖ ^ 2, J, hG, hJ, hRate, hlim⟩

/-- Spatially tested cutoff curvature responses are continuous linear maps of the test
function, converging in operator norm, at rate `ε`, to the response of the uncut row. -/
theorem IsInitialClassFlow.exists_testedCutoffCurvatureResponse_clm
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) :
    ∃ (Λ : ℝ → C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P)
      (Λ₀ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P) (C : ℝ), 0 ≤ C ∧
      (∀ ε, 0 < ε → ∀ φ : C(Torus2, OneFormVal 𝔤),
        ∃ g : cylindricalIntervalClosure (OneFormVal 𝔤),
          (g : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalTimeWindow b (fun z => rhoEps ρ ε ((b : ℝ) - z.1) •
              ∫ x : Torus2, (q z.1 z.2 b x).adjoint (φ x)) ∧
          Λ ε φ = hW.cylindricalIntegration g) ∧
      (∀ φ : C(Torus2, OneFormVal 𝔤),
        ∀ hrow : MemLp (spatialTestedRow q b ⇑φ) 2 (volume : Measure (ℝ × Torus2)),
        ∃ j : cylindricalIntervalClosure (OneFormVal 𝔤),
          (j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) = hrow.toLp _ ∧
          Λ₀ φ = hW.cylindricalIntegration j) ∧
      (∀ ε, ε ≤ 0 → Λ ε = Λ₀) ∧
      ∀ ε, 0 < ε → ‖Λ ε - Λ₀‖ ≤ C * ε := by
  classical
  obtain ⟨C, hC0, hU⟩ :=
    hI.exists_testedCutoffCurvatureResponse_uniform_tendsto hκ hb hbT hq hρ hW
  choose hrow G J hG hJ hRate _ using hU
  obtain ⟨K, hK0, hK⟩ := hI.exists_norm_integral_adjoint_curvatureKernel_test_le hκ hbT hq
  let I := hW.cylindricalIntegration
  let c : ℝ := (volume : Measure (ℝ × Torus2)).real (Ioo (0 : ℝ) b ×ˢ (univ : Set Torus2))
  -- linearity of the represented rows
  have hSadd (φ ψ : C(Torus2, OneFormVal 𝔤)) :
      spatialTestedRow q b ⇑(φ + ψ) = spatialTestedRow q b ⇑φ + spatialTestedRow q b ⇑ψ := by
    rw [ContinuousMap.coe_add]
    exact spatialTestedRow_add hbT hq.1 φ.continuous ψ.continuous
  have hSsmul (a : ℝ) (φ : C(Torus2, OneFormVal 𝔤)) :
      spatialTestedRow q b ⇑(a • φ) = a • spatialTestedRow q b ⇑φ := by
    rw [ContinuousMap.coe_smul]
    exact spatialTestedRow_smul q b a ⇑φ
  -- uncut inputs
  have hJae (φ : C(Torus2, OneFormVal 𝔤)) :
      ((J φ : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) :
        ℝ × Torus2 → OneFormVal 𝔤) =ᵐ[volume] spatialTestedRow q b ⇑φ := by
    rw [hJ φ]
    exact (hrow φ).coeFn_toLp
  let Jₗ : C(Torus2, OneFormVal 𝔤) →ₗ[ℝ] cylindricalIntervalClosure (OneFormVal 𝔤) :=
    closureLinearMapOfAERows J (fun φ => spatialTestedRow q b ⇑φ) hJae hSadd hSsmul
  -- cutoff inputs, represented as `window((ρ_ε - 1) • row) + row`
  let R : ℝ → C(Torus2, OneFormVal 𝔤) → ℝ × Torus2 → OneFormVal 𝔤 := fun ε φ =>
    cylindricalTimeWindow b
        (fun p => (rhoEps ρ ε ((b : ℝ) - p.1) - 1) • spatialTestedRow q b ⇑φ p) +
      spatialTestedRow q b ⇑φ
  have hGae (ε : ℝ) (hε : 0 < ε) (φ : C(Torus2, OneFormVal 𝔤)) :
      ((G φ ε : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) :
        ℝ × Torus2 → OneFormVal 𝔤) =ᵐ[volume] R ε φ := by
    filter_upwards [hG φ ε hε] with z hz
    rw [hz]
    exact eq_add_of_sub_eq (congrFun (cutoffTestedRow_sub_spatialTestedRow hρ hε b q ⇑φ) z)
  have hRadd (ε : ℝ) (φ ψ : C(Torus2, OneFormVal 𝔤)) : R ε (φ + ψ) = R ε φ + R ε ψ := by
    funext z
    simp only [R, hSadd, Pi.add_apply, cylindricalTimeWindow]
    by_cases hz : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
    · simp only [indicator_of_mem hz, smul_add]
      abel
    · simp only [indicator_of_notMem hz]
      abel
  have hRsmul (ε a : ℝ) (φ : C(Torus2, OneFormVal 𝔤)) : R ε (a • φ) = a • R ε φ := by
    funext z
    simp only [R, hSsmul, Pi.add_apply, Pi.smul_apply, cylindricalTimeWindow, smul_add]
    by_cases hz : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ)
    · simp only [indicator_of_mem hz]
      rw [smul_comm a]
    · simp only [indicator_of_notMem hz, smul_zero]
  -- bounds: deterministic envelope for `J`, Wiener isometry + uniform rate for the difference
  have hJnorm (φ : C(Torus2, OneFormVal 𝔤)) : ‖J φ‖ ≤ K * Real.sqrt c * ‖φ‖ := by
    have h := norm_toLp_spatialTestedRow_le (mul_nonneg hK0 (norm_nonneg φ)) (hrow φ)
      (fun r hr y => hK r hr y φ)
    calc
      ‖J φ‖ = ‖(J φ : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))‖ := rfl
      _ = ‖(hrow φ).toLp (spatialTestedRow q b ⇑φ)‖ := by rw [hJ φ]
      _ ≤ K * ‖φ‖ * Real.sqrt c := h
      _ = K * Real.sqrt c * ‖φ‖ := by ring
  have hdiff (ε : ℝ) (hε : 0 < ε) (φ : C(Torus2, OneFormVal 𝔤)) :
      ‖I (G φ ε) - I (J φ)‖ ≤ Real.sqrt C * ε * ‖φ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε.le) (norm_nonneg _))).1 ?_
    calc
      ‖I (G φ ε) - I (J φ)‖ ^ 2 ≤ C * ‖φ‖ ^ 2 * ε ^ 2 := hRate φ ε hε
      _ = (Real.sqrt C * ε * ‖φ‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC0]
        ring
  -- the continuous linear maps
  let Λ₀ : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P :=
    (I.toLinearMap.comp Jₗ).mkContinuous (K * Real.sqrt c) fun φ => by
      change ‖I (J φ)‖ ≤ _
      rw [LinearIsometry.norm_map]
      exact hJnorm φ
  let Λpos (ε : ℝ) (hε : 0 < ε) : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P :=
    (I.toLinearMap.comp (closureLinearMapOfAERows (fun φ => G φ ε) (R ε) (hGae ε hε)
      (hRadd ε) (hRsmul ε))).mkContinuous (K * Real.sqrt c + Real.sqrt C * ε) fun φ => by
      change ‖I (G φ ε)‖ ≤ _
      calc
        ‖I (G φ ε)‖ ≤ ‖I (J φ)‖ + ‖I (G φ ε) - I (J φ)‖ := norm_le_insert' _ _
        _ ≤ K * Real.sqrt c * ‖φ‖ + Real.sqrt C * ε * ‖φ‖ := by
          rw [LinearIsometry.norm_map]
          exact add_le_add (hJnorm φ) (hdiff ε hε φ)
        _ = (K * Real.sqrt c + Real.sqrt C * ε) * ‖φ‖ := by ring
  let Λ : ℝ → C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P := fun ε =>
    if h : 0 < ε then Λpos ε h else Λ₀
  have hΛ (ε : ℝ) (hε : 0 < ε) : Λ ε = Λpos ε hε := dif_pos hε
  refine ⟨Λ, Λ₀, Real.sqrt C, Real.sqrt_nonneg C, fun ε hε φ => ?_, fun φ hrow' => ?_,
    fun ε hε => dif_neg (not_lt.2 hε), fun ε hε => ?_⟩
  · exact ⟨G φ ε, hG φ ε hε,
      (congrArg (fun L : C(Torus2, OneFormVal 𝔤) →L[ℝ] Lp ℝ 2 P => L φ) (hΛ ε hε)).trans rfl⟩
  · exact ⟨J φ, hJ φ, rfl⟩
  · rw [hΛ ε hε]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Real.sqrt_nonneg C) hε.le) fun φ => ?_
    rw [ContinuousLinearMap.sub_apply]
    exact hdiff ε hε φ

end CutoffConvergence

end YangMillsGlobal
