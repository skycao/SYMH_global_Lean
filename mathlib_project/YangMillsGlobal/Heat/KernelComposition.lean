module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Positive-time composition of actual covariant heat kernels -/

public section

namespace YangMillsGlobal.Proofs

open MeasureTheory Set
open scoped NNReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem continuous_fundamentalSol_spatial_pair
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let Q (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := (s, v.1, t, v.2)
  have hQ : Continuous Q :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact continuousOn_univ.mp (hp.1.continuousOn.comp hQ.continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

private theorem smooth_flat_source_row {r : ℝ} (hr : 0 < r) (x : Torus2) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun y => torusHeatKernel r (x - y)) ∘ torusProj) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Q (y : Fin 2 → ℝ) := (r, ξ - y)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_const.prodMk (contDiff_const.sub contDiff_id)
  have heq : ((fun y => torusHeatKernel r (torusProj ξ - y)) ∘ torusProj) =
      (fun p : ℝ × (Fin 2 → ℝ) => torusHeatKernel p.1 (torusProj p.2)) ∘ Q := by
    funext y
    change torusHeatKernel r (torusProj ξ - torusProj y) = torusHeatKernel r (torusProj (ξ - y))
    apply congrArg (torusHeatKernel r)
    funext i
    exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (y i)).symm
  rw [heq]
  exact contDiffOn_univ.mp
    (contDiffOn_torusHeatKernel_lift.comp hQ.contDiffOn (fun _ _ => ⟨hr, mem_univ _⟩))

private theorem eq_of_continuous_and_smooth_row_tests
    {A B : Torus2 → W →L[ℝ] W} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ φ : Torus2 → W, ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) →
      (∫ y, A y (φ y)) = ∫ y, B y (φ y)) : A = B := by
  funext x
  apply ContinuousLinearMap.ext
  intro w
  let f₁ (y : Torus2) := A y w
  let f₂ (y : Torus2) := B y w
  have hc₁ : Continuous f₁ := hA.clm_apply continuous_const
  have hc₂ : Continuous f₂ := hB.clm_apply continuous_const
  let f : C(Torus2, W) := ⟨fun y => f₁ y - f₂ y, hc₁.sub hc₂⟩
  have heq : EqOn (fun r : ℝ≥0 => flatHeatEvolution r f x) (fun _ => 0) (Ioi 0) := by
    intro r hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
    change flatHeatEvolution r f x = 0
    rw [flatHeatEvolution_apply_pos_kernel_sub hr']
    let χ (y : Torus2) := torusHeatKernel r (x - y)
    have hc : Continuous χ :=
      (continuous_torusHeatKernel hr').comp (continuous_const.sub continuous_id)
    have hχ : ContDiff ℝ (⊤ : ℕ∞) (χ ∘ torusProj) := smooth_flat_source_row hr' x
    let φ (y : Torus2) := χ y • w
    have ht := h φ (hχ.smul_const w)
    simp only [φ, map_smul] at ht
    change (∫ y, χ y • (f₁ y - f₂ y)) = 0
    simp_rw [smul_sub]
    have h₁ : Integrable (fun y => χ y • f₁ y) volume :=
      (hc.smul hc₁).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ : Integrable (fun y => χ y • f₂ y) volume :=
      (hc.smul hc₂).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_sub h₁ h₂]
    exact sub_eq_zero.mpr ht
  have hcont : Continuous (fun r : ℝ≥0 => flatHeatEvolution r f x) :=
    (ContinuousMap.evalCLM ℝ x).continuous.comp (continuous_flatHeatEvolution f)
  have hex : (0 : ℝ≥0) ∈ closure (Ioi (0 : ℝ≥0)) := by
    rw [closure_Ioi]
    exact le_rfl
  have hz := heq.closure hcont continuous_const hex
  change flatHeatEvolution 0 f x = 0 at hz
  rw [flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at hz
  change A x w - B x w = 0 at hz
  exact sub_eq_zero.mp hz

private theorem fundamental_kernel_comp
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s r t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hProp : ∀ {u : ℝ → Torus2 → W}, IsClassicalSolOn L (Icc s T) u →
      ∀ x, (∫ z, p r z t x (u r z)) = u t x) (y x : Torus2) :
    p s y t x = ∫ z, (p r z t x).comp (p s y r z) := by
  let : NormedAddCommGroup (W →L[ℝ] W) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let A (y : Torus2) := p s y t x
  let R (z : Torus2) := p r z t x
  let P (y z : Torus2) := (R z).comp (p s y r z)
  let C (y : Torus2) := ∫ z, P y z
  have hAR := continuous_fundamentalSol_spatial_pair hp hs (hsr.trans hrt) ht
  have hRR := continuous_fundamentalSol_spatial_pair hp (hs.trans hsr) hrt ht
  have hM := continuous_fundamentalSol_spatial_pair hp hs hsr (hrt.le.trans ht)
  have hA : Continuous A := hAR.comp (continuous_id.prodMk continuous_const)
  have hR : Continuous R := hRR.comp (continuous_id.prodMk continuous_const)
  have hP : Continuous (fun z : Torus2 × Torus2 => P z.1 z.2) :=
    (hR.comp continuous_snd).clm_comp hM
  have hC : Continuous C := by
    simpa only [C, setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (f := P) (s := univ) hP isCompact_univ
  have hEq : A = C := by
    apply eq_of_continuous_and_smooth_row_tests hA hC
    intro φ hφ
    have hcφ := continuous_of_continuous_comp_torusProj hφ.continuous
    obtain ⟨u, hu, _, huRep⟩ := hp.2 s ⟨hs, (hsr.trans hrt).trans_le ht⟩ φ hφ
    have hprop := hProp hu x
    have hIP (y : Torus2) : Integrable (P y) volume := by
      have hpc : Continuous (P y) :=
        hP.comp (continuous_const.prodMk continuous_id :
          Continuous (fun z : Torus2 => (y, z)))
      exact hpc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hMφ (z : Torus2) : Integrable (fun y => p s y r z (φ y)) volume :=
      ((hM.comp (continuous_id.prodMk continuous_const)).clm_apply hcφ)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hswap : Integrable (fun yz : Torus2 × Torus2 => P yz.1 yz.2 (φ yz.1))
        ((volume : Measure Torus2).prod volume) :=
      (hP.clm_apply (hcφ.comp continuous_fst)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    calc
      (∫ y, A y (φ y)) = u t x := (huRep t ⟨hsr.trans hrt, ht⟩ x).symm
      _ = ∫ z, R z (u r z) := hprop.symm
      _ = ∫ z, ∫ y, P y z (φ y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          change R z (u r z) = ∫ y, P y z (φ y)
          rw [huRep r ⟨hsr, hrt.le.trans ht⟩ z]
          simpa only [P, ContinuousLinearMap.comp_apply] using
            ((R z).integral_comp_comm (hMφ z)).symm
      _ = ∫ y, ∫ z, P y z (φ y) := (integral_integral_swap hswap).symm
      _ = ∫ y, C y (φ y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change (∫ z, P y z (φ y)) = (∫ z, P y z) (φ y)
          exact (ContinuousLinearMap.integral_apply (hIP y) (φ y)).symm
  exact congrFun hEq y

variable {n : ℕ} {𝔨 V E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual scalar covariant heat kernel composes across a positive intermediate time. -/
theorem isCovHeatKernel_comp
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Icc r T ×ˢ univ)) (y x : Torus2) :
    p s y t x = ∫ z, (p r z t x).comp (p s y r z) :=
  fundamental_kernel_comp hp hs hsr hrt ht
    (fun hu => integral_covHeatKernel_apply_classical_eq act hskew
      hp hsr.le (hs.trans hsr) hrt ht hB hu) y x

/-- The actual one-form curvature heat kernel composes across a positive intermediate time. -/
theorem isCovHeatKernelCurv_comp
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Icc r T ×ˢ univ)) (y x : Torus2) :
    q s y t x = ∫ z, (q r z t x).comp (q s y r z) :=
  fundamental_kernel_comp hq hs hsr hrt ht
    (fun hu => integral_covHeatKernelCurv_apply_classical_eq S act hskew
      hq hsr.le (hs.trans hsr) hrt ht hB hu) y x

/-- Composition for the canonical adjoint-carrier curvature kernel of a Yang–Mills flow. -/
theorem isCovHeatKernelCurv_bracket_comp
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T) (y x : Torus2) :
    q s y t x = ∫ z, (q r z t x).comp (q s y r z) := by
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2)) (Icc r T ×ˢ univ) :=
    hB.1.mono fun _ hu => ⟨⟨(hs.trans hsr).trans_le hu.1.1, hu.1.2⟩, hu.2⟩
  exact isCovHeatKernelCurv_comp S S.bracket S.inner_bracket_left hq hs hsr hrt ht hSmooth y x

private theorem continuous_kernel_composition_row
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    Continuous (fun z => p s z t x) :=
  (continuous_fundamentalSol_spatial_pair hp hs hst ht).comp
    (continuous_id.prodMk continuous_const)

private theorem continuous_kernel_composition_column
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y : Torus2) :
    Continuous (fun z => p s y t z) :=
  (continuous_fundamentalSol_spatial_pair hp hs hst ht).comp
    (continuous_const.prodMk continuous_id)

private theorem adjoint_apply_integral_comp
    {L M : Torus2 → W →L[ℝ] W} (hL : Continuous L) (hM : Continuous M) (w : W) :
    (∫ z, (L z).comp (M z)).adjoint w = ∫ z, (M z).adjoint ((L z).adjoint w) := by
  let P (z : Torus2) := (L z).comp (M z)
  let U (z : Torus2) := (M z).adjoint ((L z).adjoint w)
  have hp : Continuous P := hL.clm_comp hM
  have hLw : Continuous (fun z => (L z).adjoint w) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hL).clm_apply continuous_const
  have hu : Continuous U :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hM).clm_apply hLw
  have hpInt : Integrable P volume :=
    hp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have huInt : Integrable U volume :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply ext_inner_right ℝ
  intro v
  have hpv : Integrable (fun z => P z v) volume :=
    (hp.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  change inner ℝ ((∫ z, P z).adjoint w) v = inner ℝ (∫ z, U z) v
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.integral_apply hpInt]
  calc
    inner ℝ w (∫ z, P z v) = ∫ z, inner ℝ w (P z v) :=
      ((innerSL ℝ w).integral_comp_comm hpv).symm
    _ = ∫ z, inner ℝ v (U z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change inner ℝ w (L z (M z v)) = inner ℝ v ((M z).adjoint ((L z).adjoint w))
        symm
        calc
          _ = inner ℝ ((M z).adjoint ((L z).adjoint w)) v := real_inner_comm _ _
          _ = inner ℝ ((L z).adjoint w) (M z v) :=
            (M z).adjoint_inner_left v ((L z).adjoint w)
          _ = _ := (L z).adjoint_inner_left (M z v) w)
    _ = inner ℝ v (∫ z, U z) := (innerSL ℝ v).integral_comp_comm huInt
    _ = _ := real_inner_comm _ _

private theorem norm_integral_evaluated_adjoint_le_sqrt_mul_sqrt
    {L M : Torus2 → W →L[ℝ] W} (hL : Continuous L) (hM : Continuous M) (w : W) :
    ‖∫ z, (M z).adjoint ((L z).adjoint w)‖ ≤
      Real.sqrt (∫ z, ‖M z‖ ^ 2) * Real.sqrt (∫ z, ‖(L z).adjoint w‖ ^ 2) := by
  let f (z : Torus2) := ‖M z‖
  let g (z : Torus2) := ‖(L z).adjoint w‖
  let U (z : Torus2) := (M z).adjoint ((L z).adjoint w)
  let A : (W →L[ℝ] W) →ₗᵢ[ℝ] W →L[ℝ] W := ContinuousLinearMap.adjoint.toLinearIsometry
  have hLw : Continuous (fun z => (L z).adjoint w) :=
    (A.continuous.comp hL).clm_apply continuous_const
  have hf : Continuous f := hM.norm
  have hg : Continuous g := hLw.norm
  have hU : Continuous U := (A.continuous.comp hM).clm_apply hLw
  have hf₂ : MemLp f (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hg₂ : MemLp g (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      ((hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun z => norm_nonneg (M z)))
    (Filter.Eventually.of_forall (fun z => norm_nonneg ((L z).adjoint w))) hf₂ hg₂
  have hfg : Integrable (fun z => f z * g z) volume :=
    (hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hStep : (∫ z, ‖U z‖) ≤ ∫ z, f z * g z := by
    refine integral_mono (hU.norm.integrable_of_hasCompactSupport (.of_compactSpace _)) hfg ?_
    intro z
    exact ((M z).adjoint.le_opNorm _).trans_eq
      (congrArg (· * g z) (A.norm_map (M z)))
  exact (norm_integral_le_integral_norm U).trans (hStep.trans
    (by simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hH))

/-- The evaluated adjoint scalar kernel composes in reverse order. -/
theorem isCovHeatKernel_adjoint_comp_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Icc r T ×ˢ univ)) (y x : Torus2) (w : E) :
    (p s y t x).adjoint w = ∫ z, (p s y r z).adjoint ((p r z t x).adjoint w) := by
  have h := (show IsFundamentalSolOn (fun r => covLap act (B r)) T p from hp)
  rw [isCovHeatKernel_comp act hskew hp hs hsr hrt ht hB y x]
  exact adjoint_apply_integral_comp
    (continuous_kernel_composition_row h (hs.trans hsr) hrt ht x)
    (continuous_kernel_composition_column h hs hsr (hrt.le.trans ht) y) w

/-- The evaluated adjoint curvature kernel composes in reverse order on the adjoint carrier. -/
theorem isCovHeatKernelCurv_bracket_adjoint_comp_apply
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (y x : Torus2) (w : OneFormVal 𝔨) :
    (q s y t x).adjoint w = ∫ z, (q s y r z).adjoint ((q r z t x).adjoint w) := by
  have h := (show IsFundamentalSolOn (fun r => covLapCurv S S.bracket (B r)) T q from hq)
  rw [isCovHeatKernelCurv_bracket_comp S hB hq hs hsr hrt ht y x]
  exact adjoint_apply_integral_comp
    (continuous_kernel_composition_row h (hs.trans hsr) hrt ht x)
    (continuous_kernel_composition_column h hs hsr (hrt.le.trans ht) y) w

/-- The two positive-time factors in adjoint curvature composition are controlled
separately in spatial L². -/
theorem norm_isCovHeatKernelCurv_bracket_adjoint_le_sqrt_mul_sqrt
    (S : YMHSetting n 𝔨 V) {T s r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ T)
    (y x : Torus2) (w : OneFormVal 𝔨) :
    ‖(q s y t x).adjoint w‖ ≤
      Real.sqrt (∫ z, ‖q s y r z‖ ^ 2) * Real.sqrt (∫ z, ‖(q r z t x).adjoint w‖ ^ 2) := by
  have h := (show IsFundamentalSolOn (fun r => covLapCurv S S.bracket (B r)) T q from hq)
  rw [isCovHeatKernelCurv_bracket_adjoint_comp_apply S hB hq hs hsr hrt ht y x w]
  exact norm_integral_evaluated_adjoint_le_sqrt_mul_sqrt
    (continuous_kernel_composition_row h (hs.trans hsr) hrt ht x)
    (continuous_kernel_composition_column h hs hsr (hrt.le.trans ht) y) w

end YangMillsGlobal.Proofs
