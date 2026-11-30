/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Heat.SourceDerivativeLpBound

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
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

private theorem ae_mem_Ioo_of_mem_Ioc (a t : ℝ) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc a t → s ∈ Ioo a t := by
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := a) (b := t)] with s hs hsI
  exact (Iff.of_eq hs).mpr hsI

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem intervalIntegrable_slab_continuousMap
    {a t : ℝ} (hat : a < t) {f : ℝ → C(Torus2, E)} {F : ℝ → Torus2 → E}
    (hf : ContinuousOn f (Ioo a t))
    (hRep : ∀ s ∈ Ioo a t, ⇑(f s) = F s)
    {M : ℝ} (hM : ∀ s ∈ Ioo a t, ∀ x, ‖F s x‖ ≤ M) :
    IntervalIntegrable f volume a t := by
  have hn (s : ℝ) (hs : s ∈ Ioo a t) : ‖f s‖ ≤ max M 0 := by
    refine (ContinuousMap.norm_le _ (le_max_right _ _)).2 fun x => ?_
    change ‖(f s : Torus2 → E) x‖ ≤ _
    rw [hRep s hs]
    exact (hM s hs x).trans (le_max_left _ _)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le]
  refine ⟨hf.aestronglyMeasurable measurableSet_Ioo,
    HasFiniteIntegral.restrict_of_bounded (C := max M 0)
      (lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top) ?_⟩
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hn)

private theorem coe_intervalIntegral_slab_continuousMap
    {a t : ℝ} (hat : a < t) {f : ℝ → C(Torus2, E)} {F : ℝ → Torus2 → E}
    (hf : IntervalIntegrable f volume a t)
    (hRep : ∀ s ∈ Ioo a t, ⇑(f s) = F s) :
    (fun x => ∫ s in a..t, F s x) = ⇑(∫ s in a..t, f s) := by
  funext x
  have heval := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm hf
  change (∫ s in a..t, (f s) x) = (∫ s in a..t, f s) x at heval
  rw [← heval]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_mem_Ioc a t] with s hs hsI
  rw [uIoc_of_le hat.le] at hsI
  rw [hRep s (hs hsI)]

section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem norm_toLp_four_le_of_eLpNorm_le
    (f : C(Torus2, E)) {F : Torus2 → E} (hRep : ⇑f = F)
    {m : ℝ} (hm : 0 ≤ m) (hNorm : eLpNorm F 4 volume ≤ ENNReal.ofReal m) :
    ‖ContinuousMap.toLp (E := E) 4 (volume : Measure Torus2) ℝ f‖ ≤ m := by
  rw [Lp.norm_def]
  have he : eLpNorm (⇑(ContinuousMap.toLp (E := E) 4 volume ℝ f)) 4 volume =
      eLpNorm F 4 volume := by
    rw [← hRep]
    exact eLpNorm_congr_ae
      (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) (volume : Measure Torus2) f)
  rw [he]
  exact ENNReal.toReal_le_of_le_ofReal hm hNorm

end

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
  have hfint := intervalIntegrable_slab_continuousMap hat hfcont hf_in hM
  let L : C(Torus2, E) →L[ℝ] Lp E 4 (volume : Measure Torus2) :=
    ContinuousMap.toLp (E := E) 4 volume ℝ
  have hnorm : ‖L (∫ s in a..t, f s)‖ ≤ ∫ s in a..t, g s := by
    rw [← L.intervalIntegral_comp_comm hfint]
    refine intervalIntegral.norm_integral_le_of_norm_le hat.le ?_ hg
    filter_upwards [ae_mem_Ioo_of_mem_Ioc a t] with s hs hsI
    have hs' := hs hsI
    exact norm_toLp_four_le_of_eLpNorm_le (f s) (hf_in s hs') (hg0 s hs') (hFg s hs')
  rw [coe_intervalIntegral_slab_continuousMap hat hfint hf_in]
  calc
    eLpNorm (⇑(∫ s in a..t, f s)) 4 volume
        = eLpNorm (⇑(L (∫ s in a..t, f s))) 4 volume :=
          (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ)
            (volume : Measure Torus2) (∫ s in a..t, f s))).symm
    _ = ENNReal.ofReal ‖L (∫ s in a..t, f s)‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hnorm

private theorem tendsto_intervalIntegral_tail_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {t : ℝ} (ht : 0 < t) {f : ℝ → G} (hf : IntervalIntegrable f volume 0 t) :
    Tendsto (fun a => ∫ s in a..t, f s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  have hNear : uIcc (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) := by
    rw [uIcc_of_le ht.le]
    exact mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self
  have hprim := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hZero : Tendsto (fun a => ∫ s in (0 : ℝ)..a, f s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using
      (hprim 0 left_mem_uIcc).mono_left (nhdsWithin_le_of_mem hNear)
  have hDiff : Tendsto (fun a => (∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..a, f s)
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hZero
  apply hDiff.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  have hfirst := hf.mono_set' (by
    rw [uIoc_of_le ha.1.le, uIoc_of_le ht.le]
    exact Ioc_subset_Ioc_right ha.2.le)
  have hsecond := hf.mono_set' (by
    rw [uIoc_of_le ha.2.le, uIoc_of_le ht.le]
    exact Ioc_subset_Ioc_left ha.1.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hsecond]
  abel

private theorem exists_lp_limit_intervalIntegral_of_slab_continuous
    {t : ℝ} (ht : 0 < t) (F : ℝ → Torus2 → E)
    (hF : ∀ a, 0 < a → a < t → Continuous (fun z : Ioo a t × Torus2 => F z.1 z.2))
    (hM : ∀ a, 0 < a → a < t → ∃ M : ℝ, ∀ s ∈ Ioo a t, ∀ x, ‖F s x‖ ≤ M)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (hg0 : ∀ s ∈ Ioo 0 t, 0 ≤ g s)
    (hFg : ∀ s ∈ Ioo 0 t, eLpNorm (F s) 4 volume ≤ ENNReal.ofReal (g s)) :
    ∃ Φ : Lp E 4 (volume : Measure Torus2),
      ‖Φ‖ ≤ ∫ s in 0..t, g s ∧
      Tendsto (fun a => eLpNorm (fun x => (∫ s in a..t, F s x) - Φ x) 4 volume)
        (𝓝[>] 0) (𝓝 0) := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hFs (s : ℝ) (hs : s ∈ Ioo 0 t) : Continuous (F s) := by
    let z : Ioo (s / 2) t := ⟨s, half_lt_self hs.1, hs.2⟩
    exact (hF (s / 2) (half_pos hs.1) ((half_lt_self hs.1).trans hs.2)).comp
      (show Continuous (fun x : Torus2 => (z, x)) from continuous_const.prodMk continuous_id)
  let fC (s : ℝ) : C(Torus2, E) :=
    if hs : s ∈ Ioo 0 t then ⟨F s, hFs s hs⟩ else 0
  have hRep (s : ℝ) (hs : s ∈ Ioo 0 t) : ⇑(fC s) = F s := by
    simp only [fC, dite_eq_left hs]
    rfl
  have hfCcont (a : ℝ) (ha : 0 < a) (hat : a < t) : ContinuousOn fC (Ioo a t) := by
    let G : C(Ioo a t × Torus2, E) := ⟨_, hF a ha hat⟩
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Ioo a t => fC s)
    have heq : (fun s : Ioo a t => fC s) = G.curry := by
      funext s
      ext x
      change (fC s : Torus2 → E) x = F s x
      rw [hRep s ⟨ha.trans s.property.1, s.property.2⟩]
    rw [heq]
    exact G.curry.continuous
  let L : C(Torus2, E) →L[ℝ] Lp E 4 (volume : Measure Torus2) :=
    ContinuousMap.toLp (E := E) 4 volume ℝ
  let f (s : ℝ) := L (fC s)
  have hfcont : ContinuousOn f (Ioo 0 t) := by
    intro s hs
    exact ((L.continuous.comp_continuousOn
      (hfCcont (s / 2) (half_pos hs.1) ((half_lt_self hs.1).trans hs.2))).continuousAt
        (Ioo_mem_nhds (half_lt_self hs.1) hs.2)).continuousWithinAt
  have hfn (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖f s‖ ≤ g s :=
    norm_toLp_four_le_of_eLpNorm_le (fC s) (hRep s hs) (hg0 s hs) (hFg s hs)
  have hfint : IntervalIntegrable f volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    have hgI := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 hg
    exact hgI.mono' (hfcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hfn))
  let Φ := ∫ s in (0 : ℝ)..t, f s
  refine ⟨Φ, ?_, ?_⟩
  · refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_ hg
    filter_upwards [ae_mem_Ioo_of_mem_Ioc 0 t] with s hs hsi
    exact hfn s (hs hsi)
  · have hTail : Tendsto (fun a => ∫ s in a..t, f s) (𝓝[>] 0) (𝓝 Φ) :=
      tendsto_intervalIntegral_tail_zero ht hfint
    have hNorm : Tendsto (fun a => ‖(∫ s in a..t, f s) - Φ‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (hTail.sub (tendsto_const_nhds (x := Φ))).norm
    have hEnorm : Tendsto (fun a => ENNReal.ofReal ‖(∫ s in a..t, f s) - Φ‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hNorm
    apply hEnorm.congr'
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha
    obtain ⟨M, hBound⟩ := hM a ha.1 ha.2
    have hRepa (s : ℝ) (hs : s ∈ Ioo a t) : ⇑(fC s) = F s :=
      hRep s ⟨ha.1.trans hs.1, hs.2⟩
    have hCi := intervalIntegrable_slab_continuousMap ha.2 (hfCcont a ha.1 ha.2) hRepa hBound
    have hlp : ⇑(∫ s in a..t, f s) =ᵐ[(volume : Measure Torus2)]
        fun x => ∫ s in a..t, F s x := by
      rw [show (∫ s in a..t, f s) = L (∫ s in a..t, fC s) from L.intervalIntegral_comp_comm hCi,
        coe_intervalIntegral_slab_continuousMap ha.2 hCi hRepa]
      exact ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ)
        (volume : Measure Torus2) (∫ s in a..t, fC s)
    have hEq : ⇑((∫ s in a..t, f s) - Φ) =ᵐ[(volume : Measure Torus2)]
        fun x => (∫ s in a..t, F s x) - Φ x := by
      filter_upwards [Lp.coeFn_sub (∫ s in a..t, f s) Φ, hlp] with x hs hx
      rw [hs, Pi.sub_apply, hx]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae hEq

private theorem ae_intervalIntegrable_and_eq_intervalIntegral_of_lp_limit
    {t : ℝ} (ht : 0 < t) (F : ℝ → Torus2 → E)
    (hF : ∀ a, 0 < a → a < t → Continuous (fun z : Ioo a t × Torus2 => F z.1 z.2))
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (hFg : ∀ s ∈ Ioo 0 t, eLpNorm (F s) 4 volume ≤ ENNReal.ofReal (g s))
    (Φ : Lp E 4 (volume : Measure Torus2))
    (hLim : Tendsto (fun a => eLpNorm (fun x => (∫ s in a..t, F s x) - Φ x) 4 volume)
      (𝓝[>] 0) (𝓝 0)) :
    (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => F s x) volume 0 t) ∧
      ⇑Φ =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, F s x := by
  let slab (a : ℝ) := Ioo a t ×ˢ (univ : Set Torus2)
  have hOpen (a : ℝ) : IsOpen (slab a) := isOpen_Ioo.prod isOpen_univ
  let J (z : ℝ × Torus2) := F z.1 z.2
  have hJoint : ContinuousOn J (slab 0) := by
    rw [(hOpen 0).continuousOn_iff]
    rintro ⟨s, x⟩ ⟨hs, -⟩
    have hSmall : (s, x) ∈ slab (s / 2) := ⟨⟨half_lt_self hs.1, hs.2⟩, mem_univ _⟩
    refine ContinuousOn.continuousAt ?_ ((hOpen (s / 2)).mem_nhds hSmall)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hF (s / 2) (half_pos hs.1) (hSmall.1.1.trans hs.2)).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.2.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  let ν := (volume : Measure Torus2)
  have hMeas : AEStronglyMeasurable J (μ.prod ν) := by
    rw [show μ.prod ν = ((volume : Measure ℝ).prod ν).restrict (slab 0) from by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := ν) (Ioo 0 t) univ)]
    exact hJoint.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  let mass := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)
  have hMass : mass < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
  have hgI : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 hg
  have hProd : Integrable J (μ.prod ν) := by
    refine ⟨hMeas, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hMeas.enorm]
    calc
      _ ≤ ∫⁻ s, ENNReal.ofReal (g s) * mass ∂μ := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        calc
          _ ≤ eLpNorm (F s) 1 ν := lintegral_enorm_le_eLpNorm_one
          _ ≤ eLpNorm (F s) 4 ν * mass :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (by norm_num) (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right (hFg s hs) zero_le
      _ = (∫⁻ s, ENNReal.ofReal (g s) ∂μ) * mass :=
        lintegral_mul_const' mass _ hMass.ne
      _ < ⊤ := ENNReal.mul_lt_top hgI.lintegral_lt_top hMass
  have hSlice : ∀ᵐ x ∂ν, IntervalIntegrable (fun s => F s x) volume 0 t := by
    filter_upwards [hProd.prod_left_ae] with x hx
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).2 hx
  have hMeasure : TendstoInMeasure ν (fun a x => ∫ s in a..t, F s x) (𝓝[>] 0) ⇑Φ :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 4) (by norm_num) hLim
  obtain ⟨a, ha, hAe⟩ := hMeasure.exists_seq_tendsto_ae'
  refine ⟨hSlice, ?_⟩
  filter_upwards [hSlice, hAe] with x hx hxLim
  exact tendsto_nhds_unique hxLim ((tendsto_intervalIntegral_tail_zero ht hx).comp ha)

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_weighted_sourceDerivative_slice_le (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) →
      (∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ (j : Fin 2) {u : Torus2 → E} {L M : ℝ}, ContDiff ℝ 1 (u ∘ torusProj) →
      eLpNorm u 4 volume ≤ ENNReal.ofReal (L * s ^ (-β)) →
      sourceCovariantGradientControlSq S act B s t ≤ M →
      eLpNorm (fun x => ∫ y, p s y t x (covD act (B s) j u y)) 4 volume ≤
        ENNReal.ofReal ((C * L * Real.sqrt (1 + M)) *
          (s ^ (-β) / Real.sqrt (min s (t - s)))) := by
  obtain ⟨C, hC, hGrad⟩ := exists_eLpNorm_four_sourceDerivative_integral_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S act hLie hskew s t T B hB p hp hs hst ht hLag j u L M hu huLp hLoss
  have hRoot :
      Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) ≤ Real.sqrt (1 + M) :=
    Real.sqrt_le_sqrt (by linarith)
  have hConst : 0 ≤ C * Real.sqrt (1 + M) / Real.sqrt (min s (t - s)) :=
    div_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  calc
    _ ≤ ENNReal.ofReal (C * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) /
          Real.sqrt (min s (t - s))) * eLpNorm u 4 volume :=
      hGrad S act hLie hskew hB hp hs hst ht hLag j hu
    _ ≤ ENNReal.ofReal (C * Real.sqrt (1 + M) / Real.sqrt (min s (t - s))) *
          ENNReal.ofReal (L * s ^ (-β)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hConst]
      congr 1
      ring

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
  obtain ⟨C₀, hC₀, hGrad⟩ := exists_weighted_sourceDerivative_slice_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V) ((α + κ) / 2)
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
    exact hGrad S act hLie hskew hB hp hs0 hs.2 ht hLag j huSlice (huLp s hs) (hLoss s hs)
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

/-- The source-derivative Duhamel integral from time zero exists at almost every spatial point.
It represents the strong L⁴ limit of the positive cutoffs and satisfies the weighted estimate
of the scalar source term in L6651–6667. -/
theorem exists_lp_limit_sourceDerivativeDuhamel_eq_integral {α κ : ℝ} (hακ : α + κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) →
      (∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) →
      ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < t → t ≤ T → t ≤ 1 → ∀ (j : Fin 2) {u : ℝ → Torus2 → E} {L M : ℝ},
      0 ≤ L →
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (u s) 4 volume ≤ ENNReal.ofReal (L * s ^ (-((α + κ) / 2)))) →
      (∀ s ∈ Ioo 0 t, sourceCovariantGradientControlSq S act B s t ≤ M) →
      ∃ Φ : Lp E 4 (volume : Measure Torus2),
        (∀ᵐ x ∂(volume : Measure Torus2),
          IntervalIntegrable (fun s => ∫ y, p s y t x (covD act (B s) j (u s) y)) volume 0 t) ∧
        (⇑Φ =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t,
          ∫ y, p s y t x (covD act (B s) j (u s) y)) ∧
        ENNReal.ofReal (t ^ (α / 2)) * ENNReal.ofReal ‖Φ‖ ≤
          ENNReal.ofReal (C * L * Real.sqrt (1 + M) * t ^ ((1 - κ) / 2)) ∧
        Tendsto (fun a => eLpNorm (fun x =>
            (∫ s in a..t, ∫ y, p s y t x (covD act (B s) j (u s) y)) - Φ x) 4 volume)
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₀, hC₀, hGrad⟩ := exists_weighted_sourceDerivative_slice_le
    (n := n) (𝔤 := 𝔤) (E := E) (V := V) ((α + κ) / 2)
  obtain ⟨K, hK, hTime⟩ := exists_sourceTimeWeight_integral_le_mul hακ
  refine ⟨C₀ * K, mul_pos hC₀ hK, ?_⟩
  intro S act hLie hskew t T B hB p hp ht0 ht ht1 j u L M hL hu huLp hLoss
  let F (s : ℝ) (x : Torus2) := ∫ y, p s y t x (covD act (B s) j (u s) y)
  let w (s : ℝ) := s ^ (-((α + κ) / 2)) / Real.sqrt (min s (t - s))
  let factor := C₀ * L * Real.sqrt (1 + M)
  have hfactor : 0 ≤ factor := mul_nonneg (mul_nonneg hC₀.le hL) (Real.sqrt_nonneg _)
  have hSlab (a : ℝ) (ha : 0 < a) (hat : a < t) :
      Continuous (fun z : Ioo a t × Torus2 => F z.1 z.2) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo a t, ∀ x, ‖F s x‖ ≤ M := by
    have hSub : Icc a t ⊆ Ioc (0 : ℝ) T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans ht⟩
    have huSub : Icc a t ⊆ Ioc (0 : ℝ) t := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
    exact continuous_and_bounded_integral_covHeatKernel_sourceDerivative act hskew ha.le hat ht
      (hB.1.mono (prod_mono_left hSub)) (hu.mono (prod_mono_left huSub)) hp j
  have hLp (s : ℝ) (hs : s ∈ Ioo 0 t) :
      eLpNorm (F s) 4 volume ≤ ENNReal.ofReal (factor * w s) :=
    hGrad S act hLie hskew hB hp hs.1 hs.2 ht ((sub_le_self t hs.1.le).trans ht1) j
      (contDiff_torusLift_slice hu ⟨hs.1, hs.2.le⟩) (huLp s hs) (hLoss s hs)
  obtain ⟨hWFull, hRate⟩ := hTime t ht0
  change IntervalIntegrable w volume 0 t at hWFull
  change t ^ (α / 2) * (∫ s in 0..t, w s) ≤ K * t ^ ((1 - κ) / 2) at hRate
  obtain ⟨Φ, hPhi, hLim⟩ := exists_lp_limit_intervalIntegral_of_slab_continuous ht0 F
    (fun a ha hat => (hSlab a ha hat).1)
    (fun a ha hat => by
      obtain ⟨H, _, hH⟩ := (hSlab a ha hat).2
      exact ⟨H, hH⟩)
    (hWFull.const_mul factor)
    (fun s hs => mul_nonneg hfactor (div_nonneg (Real.rpow_nonneg hs.1.le _) (Real.sqrt_nonneg _)))
    hLp
  obtain ⟨hSlice, hAE⟩ := ae_intervalIntegrable_and_eq_intervalIntegral_of_lp_limit ht0 F
    (fun a ha hat => (hSlab a ha hat).1) (hWFull.const_mul factor) hLp Φ hLim
  refine ⟨Φ, hSlice, hAE, ?_, hLim⟩
  calc
    _ ≤ ENNReal.ofReal (t ^ (α / 2)) * ENNReal.ofReal (∫ s in 0..t, factor * w s) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hPhi) zero_le
    _ = ENNReal.ofReal (factor * (t ^ (α / 2) * ∫ s in 0..t, w s)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), intervalIntegral.integral_const_mul]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (factor * (K * t ^ ((1 - κ) / 2))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRate hfactor)
    _ = _ := by
      congr 1
      dsimp only [factor]
      ring

/-- The actual positive-cutoff source-derivative integrals converge in L⁴ as the
cutoff tends down to zero, with the same weighted bound as on the positive slabs. -/
theorem exists_lp_limit_sourceDerivativeDuhamel {α κ : ℝ} (hακ : α + κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) →
      (∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) →
      ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < t → t ≤ T → t ≤ 1 → ∀ (j : Fin 2) {u : ℝ → Torus2 → E} {L M : ℝ},
      0 ≤ L →
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, eLpNorm (u s) 4 volume ≤ ENNReal.ofReal (L * s ^ (-((α + κ) / 2)))) →
      (∀ s ∈ Ioo 0 t, sourceCovariantGradientControlSq S act B s t ≤ M) →
      ∃ Φ : Lp E 4 (volume : Measure Torus2),
        ENNReal.ofReal (t ^ (α / 2)) * ENNReal.ofReal ‖Φ‖ ≤
          ENNReal.ofReal (C * L * Real.sqrt (1 + M) * t ^ ((1 - κ) / 2)) ∧
        Tendsto (fun a => eLpNorm (fun x =>
            (∫ s in a..t, ∫ y, p s y t x (covD act (B s) j (u s) y)) - Φ x) 4 volume)
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hIntegral⟩ := exists_lp_limit_sourceDerivativeDuhamel_eq_integral
    (n := n) (𝔤 := 𝔤) (E := E) (V := V) hακ
  refine ⟨C, hC, ?_⟩
  intro S act hLie hskew t T B hB p hp ht0 ht ht1 j u L M hL hu huLp hLoss
  obtain ⟨Φ, _, _, hBound, hLim⟩ :=
    hIntegral S act hLie hskew hB hp ht0 ht ht1 j hL hu huLp hLoss
  exact ⟨Φ, hBound, hLim⟩

end YangMillsGlobal.Proofs

end
