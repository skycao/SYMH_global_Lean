module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Heat.SourceDerivativeLpBound

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.LocallyCompact
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.SourceDerivativeTimeWeight
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Source derivatives in scalar covariant Duhamel integrals -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

private theorem continuous_fundamentalSol_sourceTime_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {a t T : ℝ} (ha : 0 ≤ a) (ht : t ≤ T)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsFundamentalSolOn L T p) :
    Continuous (fun z : Ioo a t × Torus2 × Torus2 => p z.1 z.2.1 t z.2.2) := by
  have hQ : IsOpenQuotientMap
      (Prod.map (id : Ioo a t → Ioo a t) (Prod.map torusProj torusProj)) :=
    IsOpenQuotientMap.id.prodMap
      (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)
  apply hQ.continuous_comp_iff.mp
  let R (z : Ioo a t × (Fin 2 → ℝ) × (Fin 2 → ℝ)) := ((z.1 : ℝ), z.2.1, t, z.2.2)
  have hR : Continuous R :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  exact hp.1.continuousOn.comp_continuous hR
    (fun z => ⟨ha.trans_lt z.1.property.1, z.1.property.2, ht⟩)

variable {𝔤 E : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [finiteDimensionalCoeff : FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

include finiteDimensionalCoeff in
/-- For smooth positive-cutoff data, the actual scalar heat integral applied to a source
covariant derivative is jointly continuous on the open time slab and uniformly bounded.
The bound uses the mass-one scalar majorant and the bounded derivative on the closed slab. -/
theorem continuous_and_bounded_integral_covHeatKernel_sourceDerivative
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a t T : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a t ×ˢ univ)) {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a t ×ˢ univ)) {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (j : Fin 2) :
    Continuous (fun z : Ioo a t × Torus2 => ∫ y, p z.1 y t z.2 (covD act (B z.1) j (u z.1) y)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo a t, ∀ x : Torus2,
        ‖∫ y, p s y t x (covD act (B s) j (u s) y)‖ ≤ M := by
  let D (s : ℝ) := covD act (B s) j (u s)
  have hD : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => D z.1 (torusProj z.2))
      (Icc a t ×ˢ univ) :=
    (contDiffOn_covD_torusLift act hat (m := 0) (hB.of_le (by simp)) hu j).continuousOn
  have hDc : Continuous (fun z : Ioo a t × Torus2 => D z.1 z.2) :=
    continuous_torusLift_slab (hD.mono (prod_mono_left Ioo_subset_Icc_self))
  have hK := continuous_fundamentalSol_sourceTime_pair ha ht
    (show IsFundamentalSolOn (fun r => covLap act (B r)) T p from hp)
  constructor
  · have hPerm : Continuous (fun z : (Ioo a t × Torus2) × Torus2 =>
        (z.1.1, z.2, z.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have hG : Continuous (fun z : (Ioo a t × Torus2) × Torus2 =>
        p z.1.1 z.2 t z.1.2 (D z.1.1 z.2)) :=
      (hK.comp hPerm).clm_apply
        (hDc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    let : LocallyCompactSpace (Ioo a t) := isOpen_Ioo.locallyCompactSpace
    simpa only [D, setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) hG isCompact_univ
  · obtain ⟨M, hM, hBound⟩ := exists_bound_torusLift_slab (f := D) hD
    refine ⟨M, hM, fun s hs x => ?_⟩
    have hlag := sub_pos.mpr hs.2
    have hBs (r : ℝ) (hr : r ∈ Ioo s t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
      contDiff_torusLift_slice (hB.of_le (by simp)) ⟨hs.1.le.trans hr.1.le, hr.2.le⟩
    have hMajor : Continuous (fun y => M * torusHeatKernel (t - s) (x - y)) :=
      (continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id) |>.const_mul M
    have hPoint (y : Torus2) :
        ‖p s y t x (D s y)‖ ≤ M * torusHeatKernel (t - s) (x - y) := by
      have h := norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp
        (ha.trans_lt hs.1) hs.2 ht hBs y x
      calc
        _ ≤ ‖p s y t x‖ * ‖D s y‖ := (p s y t x).le_opNorm _
        _ ≤ torusHeatKernel (t - s) (x - y) * M :=
          mul_le_mul h (hBound s (Ioo_subset_Icc_self hs) y) (norm_nonneg _)
            (torusHeatKernel_pos hlag _).le
        _ = _ := mul_comm _ _
    change ‖∫ y, p s y t x (D s y)‖ ≤ M
    calc
      _ ≤ ∫ y, M * torusHeatKernel (t - s) (x - y) :=
        norm_integral_le_of_norm_le
          (hMajor.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hPoint)
      _ = M := by
        rw [integral_const_mul, integral_sub_left_eq_self (torusHeatKernel (t - s)) volume x,
          integral_torusHeatKernel hlag, mul_one]

private theorem eLpNorm_four_intervalIntegral_le_of_continuous_slab
    {a t : ℝ} (hat : a < t) (F : ℝ → Torus2 → E)
    (hF : Continuous (fun z : Ioo a t × Torus2 => F z.1 z.2))
    {M : ℝ} (hM : ∀ s ∈ Ioo a t, ∀ x, ‖F s x‖ ≤ M)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a t)
    (hg0 : ∀ s ∈ Ioo a t, 0 ≤ g s)
    (hFg : ∀ s ∈ Ioo a t, eLpNorm (F s) 4 volume ≤ ENNReal.ofReal (g s)) :
    eLpNorm (fun x => ∫ s in a..t, F s x) 4 volume ≤
      ENNReal.ofReal (∫ s in a..t, g s) := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let G : C(Ioo a t × Torus2, E) := ⟨_, hF⟩
  let f (s : ℝ) : C(Torus2, E) :=
    if hs : s ∈ Ioo a t then G.curry ⟨s, hs⟩ else 0
  have hf_in (s : ℝ) (hs : s ∈ Ioo a t) : ⇑(f s) = F s := by
    simp only [f, dite_eq_left hs]
    rfl
  have hfcont : ContinuousOn f (Ioo a t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Ioo a t => f s)
    have heq : (fun s : Ioo a t => f s) = G.curry := by
      funext s
      simp only [f, dite_eq_left s.property]
    rw [heq]
    exact G.curry.continuous
  have hfM (s : ℝ) (hs : s ∈ Ioo a t) : ‖f s‖ ≤ max M 0 := by
    refine (ContinuousMap.norm_le _ (le_max_right _ _)).2 fun x => ?_
    change ‖(f s : Torus2 → E) x‖ ≤ _
    rw [hf_in s hs]
    exact (hM s hs x).trans (le_max_left _ _)
  have hfint : IntervalIntegrable f volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le]
    refine ⟨hfcont.aestronglyMeasurable measurableSet_Ioo,
      HasFiniteIntegral.restrict_of_bounded (C := max M 0)
        (lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top) ?_⟩
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hfM)
  let L : C(Torus2, E) →L[ℝ] Lp E 4 (volume : Measure Torus2) :=
    ContinuousMap.toLp (E := E) 4 volume ℝ
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc a t → s ∈ Ioo a t := by
    filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := a) (b := t)] with s hs hsI
    exact (Iff.of_eq hs).mpr hsI
  have hΦ : (fun x => ∫ s in a..t, F s x) = ⇑(∫ s in a..t, f s) := by
    funext x
    have heval := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm hfint
    change (∫ s in a..t, (f s) x) = (∫ s in a..t, f s) x at heval
    rw [← heval]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hsI
    rw [uIoc_of_le hat.le] at hsI
    rw [hf_in s (hs hsI)]
  have hnorm : ‖L (∫ s in a..t, f s)‖ ≤ ∫ s in a..t, g s := by
    rw [← L.intervalIntegral_comp_comm hfint]
    refine intervalIntegral.norm_integral_le_of_norm_le hat.le ?_ hg
    filter_upwards [hae] with s hs hsI
    have hs' := hs hsI
    rw [Lp.norm_def]
    have he : eLpNorm (⇑(L (f s))) 4 volume = eLpNorm (F s) 4 volume := by
      rw [← hf_in s hs']
      exact eLpNorm_congr_ae
        (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) (volume : Measure Torus2) (f s))
    rw [he]
    exact ENNReal.toReal_le_of_le_ofReal (hg0 s hs') (hFg s hs')
  rw [hΦ]
  calc
    eLpNorm (⇑(∫ s in a..t, f s)) 4 volume
        = eLpNorm (⇑(L (∫ s in a..t, f s))) 4 volume :=
          (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ)
            (volume : Measure Torus2) (∫ s in a..t, f s))).symm
    _ = ENNReal.ofReal ‖L (∫ s in a..t, f s)‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hnorm

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The weighted positive-cutoff Duhamel estimate for one source covariant derivative
in the common-gauge comparison (L6651–6667). The integration rate includes the
singularity at each endpoint of the source-time interval. -/
theorem exists_eLpNorm_four_sourceDerivativeDuhamel_cutoff_le {α κ : ℝ} (hακ : α + κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) →
      (∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) →
      ∀ {a t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < a → a < t → t ≤ T → t ≤ 1 → ∀ (j : Fin 2) {u : ℝ → Torus2 → E} {L M : ℝ},
      0 ≤ L →
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Icc a t ×ˢ univ) →
      (∀ s ∈ Ioo a t, eLpNorm (u s) 4 volume ≤ ENNReal.ofReal (L * s ^ (-((α + κ) / 2)))) →
      (∀ s ∈ Ioo a t, sourceCovariantGradientControlSq S act B s t ≤ M) →
      ENNReal.ofReal (t ^ (α / 2)) *
        eLpNorm (fun x => ∫ s in a..t, ∫ y, p s y t x (covD act (B s) j (u s) y)) 4 volume ≤
      ENNReal.ofReal (C * L * Real.sqrt (1 + M) * t ^ ((1 - κ) / 2)) := by
  obtain ⟨C₀, hC₀, hGrad⟩ := exists_eLpNorm_four_sourceDerivative_integral_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  obtain ⟨K, hK, hTime⟩ := exists_sourceTimeWeight_integral_le_mul hακ
  refine ⟨C₀ * K, mul_pos hC₀ hK, ?_⟩
  intro S act hLie hskew a t T B hB p hp ha hat ht ht1 j u L M hL hu huLp hLoss
  have ht0 : 0 < t := ha.trans hat
  have hSlab : Icc a t ⊆ Ioc (0 : ℝ) T := fun _ hs =>
    ⟨ha.trans_le hs.1, hs.2.trans ht⟩
  obtain ⟨hF, H, _, hFbound⟩ :=
    continuous_and_bounded_integral_covHeatKernel_sourceDerivative act hskew ha.le hat ht
      (hB.1.mono (prod_mono_left hSlab)) hu hp j
  let w (s : ℝ) := s ^ (-((α + κ) / 2)) / Real.sqrt (min s (t - s))
  let factor := C₀ * L * Real.sqrt (1 + M)
  have hfactor : 0 ≤ factor := mul_nonneg (mul_nonneg hC₀.le hL) (Real.sqrt_nonneg _)
  have hw0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ w s :=
    div_nonneg (Real.rpow_nonneg hs _) (Real.sqrt_nonneg _)
  obtain ⟨hWFull, hRate⟩ := hTime t ht0
  change IntervalIntegrable w volume 0 t at hWFull
  change t ^ (α / 2) * (∫ s in 0..t, w s) ≤ K * t ^ ((1 - κ) / 2) at hRate
  have hWCut : IntervalIntegrable w volume a t := hWFull.mono_set' (by
    rw [uIoc_of_le hat.le, uIoc_of_le ht0.le]
    exact Ioc_subset_Ioc_left ha.le)
  have hWInitial : IntervalIntegrable w volume 0 a := hWFull.mono_set' (by
    rw [uIoc_of_le ha.le, uIoc_of_le ht0.le]
    exact Ioc_subset_Ioc_right hat.le)
  have hCut : (∫ s in a..t, w s) ≤ ∫ s in 0..t, w s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hWInitial hWCut]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha.le fun s hs => hw0 s hs.1)
  have hRateCut : t ^ (α / 2) * (∫ s in a..t, w s) ≤ K * t ^ ((1 - κ) / 2) :=
    (mul_le_mul_of_nonneg_left hCut (Real.rpow_nonneg ht0.le _)).trans hRate
  let F (s : ℝ) (x : Torus2) := ∫ y, p s y t x (covD act (B s) j (u s) y)
  have hLp (s : ℝ) (hs : s ∈ Ioo a t) :
      eLpNorm (F s) 4 volume ≤ ENNReal.ofReal (factor * w s) := by
    have hs0 : 0 < s := ha.trans hs.1
    have hLag : t - s ≤ 1 := (sub_le_self t hs0.le).trans ht1
    have huSlice : ContDiff ℝ 1 (u s ∘ torusProj) :=
      contDiff_torusLift_slice hu (Ioo_subset_Icc_self hs)
    have hRoot :
        Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) ≤ Real.sqrt (1 + M) :=
      Real.sqrt_le_sqrt (by linarith [hLoss s hs])
    have hConst : 0 ≤ C₀ * Real.sqrt (1 + M) / Real.sqrt (min s (t - s)) :=
      div_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    calc
      _ ≤ ENNReal.ofReal (C₀ * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) /
            Real.sqrt (min s (t - s))) * eLpNorm (u s) 4 volume :=
        hGrad S act hLie hskew hB hp hs0 hs.2 ht hLag j huSlice
      _ ≤ ENNReal.ofReal (C₀ * Real.sqrt (1 + M) / Real.sqrt (min s (t - s))) *
            ENNReal.ofReal (L * s ^ (-((α + κ) / 2))) := by
        gcongr
        exact huLp s hs
      _ = _ := by
        rw [← ENNReal.ofReal_mul hConst]
        congr 1
        dsimp only [factor, w]
        ring
  have hNorm := eLpNorm_four_intervalIntegral_le_of_continuous_slab hat F hF hFbound
    (hWCut.const_mul factor) (fun s hs => mul_nonneg hfactor (hw0 s (ha.trans hs.1).le)) hLp
  calc
    _ ≤ ENNReal.ofReal (t ^ (α / 2)) * ENNReal.ofReal (∫ s in a..t, factor * w s) :=
      mul_le_mul_of_nonneg_left hNorm zero_le
    _ = ENNReal.ofReal (factor * (t ^ (α / 2) * ∫ s in a..t, w s)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), intervalIntegral.integral_const_mul]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (factor * (K * t ^ ((1 - κ) / 2))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRateCut hfactor)
    _ = _ := by
      congr 1
      dsimp only [factor]
      ring

end YangMillsGlobal.Proofs

end
