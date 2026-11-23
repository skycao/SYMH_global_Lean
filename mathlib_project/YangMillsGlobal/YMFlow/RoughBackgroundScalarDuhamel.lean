module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution

/-! # Scalar Duhamel principle on a rough-background slab

Internal helpers for #107 (§10, L12496–12507), giving the scalar analogue of
`covariantCurvature_variationOfConstants` and its zero-initial-data consequence. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. Translating time by `a` in a classical solution also translates its operator
and pulls its time set back by `τ ↦ a + τ`. -/
theorem IsClassicalSolOn.comp_const_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {I : Set ℝ} {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn L I u) (a : ℝ) :
    IsClassicalSolOn (fun τ => L (a + τ)) ((fun τ => a + τ) ⁻¹' I) (fun τ => u (a + τ)) := by
  refine ⟨hu.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨hz.1, hz.2⟩), fun t ht x => ?_⟩
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft a
  change t ∈ interior (e ⁻¹' I) at ht
  rw [← e.preimage_interior] at ht
  simpa only [Function.comp_def, one_smul] using
    (hu.2 (a + t) ht x).scomp t ((hasDerivAt_id t).const_add a)

private theorem scalarDuhamel_shifted_background (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B) :
    IsYMFlowOn S (Icc 0 2) (fun τ => B (a + τ)) := by
  refine ⟨hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩), ?_⟩
  intro t ht x
  rw [interior_Icc] at ht
  have ht' : a + t ∈ interior (Icc a (a + 2)) := by
    rw [interior_Icc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [Function.comp_def, one_smul] using
    (hB.2 (a + t) ht' x).scomp t ((hasDerivAt_id t).const_add a)

private theorem scalarDuhamel_potential_smooth (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      covLapDivergencePotential S.bracket.toContinuousBilinearMap (B z.1) (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  let act := S.bracket.toContinuousBilinearMap
  rw [contDiffOn_infty]
  intro k
  have hZ := contDiffOn_covLapZerothOrder_lift act hab (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
  have hD (j : Fin 2) := contDiffOn_torusPartial_lift
    (f := fun r => covLapFirstOrder act (B r) j) hab (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp
      (contDiffOn_covLapFirstOrder_lift act hB j)) k.succ) j
  simpa only [covLapDivergencePotential, Fin.sum_univ_two] using hZ.sub ((hD 0).add (hD 1))

private theorem scalarDuhamel_operator_eq (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {r : ℝ} {u : Torus2 → 𝔤}
    (hB : ContDiff ℝ 1 (B r ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    torusDivergenceHeatOperator
      (fun j s => covLapFirstOrder S.bracket.toContinuousBilinearMap (B s) j)
      (fun s => covLapDivergencePotential S.bracket.toContinuousBilinearMap (B s)) r u x =
      covLap S.bracket (B r) u x := by
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp
      S.bracket.toContinuousBilinearMap.toLinearMap = S.bracket := by
    ext X v
    exact S.bracket.toContinuousBilinearMap_apply X v
  let D (j : Fin 2) := covLapFirstOrder S.bracket.toContinuousBilinearMap (B r) j
  have hD (j : Fin 2) : ContDiff ℝ 1 (D j ∘ torusProj) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact ((S.bracket.toContinuousBilinearMap.comp P).contDiff.comp hB).const_smul _
  have h := covLap_eq_sum_torusPartial_divergence S.bracket.toContinuousBilinearMap hB hu x
  rw [hAct] at h
  unfold torusDivergenceHeatOperator covLapDivergencePotential
  change _ + ((∑ j, D j x (torusPartial j u x)) + _) = _
  rw [sum_clm_torusPartial_eq_sum_divergence hD (hu.of_le (by simp)), h,
    Finset.sum_sub_distrib]
  simp only [sub_add_cancel, sub_apply, sum_apply]
  abel

private theorem scalarDuhamel_kernel_continuous
    {L : ℝ → (Torus2 → 𝔤) → Torus2 → 𝔤} {b T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsFundamentalSolOn L T p) (hb : b ≤ T) :
    Continuous (fun z : Ioo (0 : ℝ) b × Torus2 × Torus2 => p z.1 z.2.1 b z.2.2) := by
  apply (IsOpenQuotientMap.id.prodMap
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap)).continuous_comp_iff.mp
  exact hp.1.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
    (fun z => ⟨z.1.property.1, z.1.property.2, hb⟩)

private theorem scalarDuhamel_endpoint_eq_kernel (S : YMHSetting n 𝔤 V)
    {r b T : ℝ} (hr : 0 < r) (hrb : r < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    (g : C(Torus2, 𝔤)) (x : Torus2) :
    let D (j : Fin 2) (s : ℝ) := covLapFirstOrder S.bracket.toContinuousBilinearMap (B s) j
    let c (s : ℝ) := covLapDivergencePotential S.bracket.toContinuousBilinearMap (B s)
    let hBs := hB.1.mono (Set.prod_mono
      (show Icc r b ⊆ Ioc 0 T from fun _ hz => ⟨hr.trans_le hz.1, hz.2.trans hb⟩) Subset.rfl)
    liftedHeatEndpointCLM hrb D c
      (fun j => (contDiffOn_covLapFirstOrder_lift _ hBs j).of_le (by simp))
      ((scalarDuhamel_potential_smooth S hrb hBs).of_le (by simp)) g x =
      ∫ y, p r y b x (g y) := by
  intro D c hBs
  let hD (j : Fin 2) := contDiffOn_covLapFirstOrder_lift S.bracket.toContinuousBilinearMap hBs j
  let hc := scalarDuhamel_potential_smooth S hrb hBs
  let hD₁ (j : Fin 2) := (hD j).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc₁ := hc.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let P := liftedHeatEndpointCLM hrb D c hD₁ hc₁
  have hF : IsFundamentalSolOn (fun s => covLap S.bracket (B s)) T p := hp
  have hSmooth (f : C(Torus2, 𝔤)) (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
      P f x = ∫ y, p r y b x (f y) := by
    let w := liftedHeatPathCLM hrb D c hD₁ hc₁ f
    let W (s : ℝ) := IccExtend hrb.le w s
    have hw := isLiftedHeatSlabMild_liftedHeatPathCLM hrb D c hD₁ hc₁ f
    have hwC : IsClassicalSolOn (fun s => covLap S.bracket (B s)) (Icc r b) (fun s y => W s y) := by
      refine ⟨contDiffOn_infty_liftedDivergenceHeatSlabMild hrb D c hD hc f w hw hf, ?_⟩
      intro s hs y
      rw [interior_Icc] at hs
      obtain ⟨A, hA, hAy⟩ := exists_hasDerivAt_heatSlabMild hrb D c
        (fun j => (hD j).of_le (by simp)) (hc.of_le (by simp)) f w hw hs
      have hTime := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt s hA
      have hWs : W s = w ⟨s, Ioo_subset_Icc_self hs⟩ :=
        IccExtend_of_mem hrb.le w (Ioo_subset_Icc_self hs)
      have hw₂ : ContDiff ℝ 2 (W s ∘ torusProj) := by
        rw [hWs]
        exact contDiff_two_of_heatSlabMild hrb D c (fun j => (hD j).of_le (by simp))
          (hc.of_le (by simp)) f w hw ⟨s, hs.1, hs.2.le⟩
      have hAy' : A y = covLap S.bracket (B s) (W s) y := by
        rw [← scalarDuhamel_operator_eq S
          ((contDiff_torusLift_slice hBs (Ioo_subset_Icc_self hs)).of_le (by simp)) hw₂ y, hWs]
        exact hAy y
      exact hTime.congr_deriv hAy'
    obtain ⟨v, hv, hv₀, hVert⟩ := hF.2 r ⟨hr, hrb.trans_le hb⟩ f hf
    have hvC : IsClassicalSolOn (fun s => covLap S.bracket (B s)) (Icc r b) v :=
      ⟨hv.1.mono (Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl),
        fun s hs => hv.2 s (interior_mono (Icc_subset_Icc_right hb) hs)⟩
    have hW₀ : W r = f := by
      change IccExtend hrb.le w r = f
      rw [IccExtend_of_mem hrb.le w ⟨le_rfl, hrb.le⟩]
      exact hw.initial
    have hU := eqOn_isClassicalSolOn_covLap S.bracket S.inner_bracket_left hrb hBs hwC hvC
      (by rw [hW₀, hv₀]) ⟨hrb.le, le_rfl⟩
    have hWb : W b = P f := IccExtend_of_mem hrb.le w ⟨hrb.le, le_rfl⟩
    exact (congrArg (fun k : C(Torus2, 𝔤) => k x) hWb).symm.trans
      ((congrFun hU x).trans (hVert b ⟨hrb, hb⟩ x))
  have hHeat : Tendsto (fun d : ℝ => flatHeatOperator d g) (𝓝[>] 0) (𝓝 g) := by
    have h := (continuousOn_flatHeatOperator_apply g).continuousWithinAt
      (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    rw [ContinuousWithinAt, flatHeatOperator_zero, ContinuousLinearMap.id_apply] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  let Q (f : C(Torus2, 𝔤)) := ∫ y, p r y b x (f y)
  have hQ (f : C(Torus2, 𝔤)) :=
    integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
      hB hp hr hrb hb f x
  have hDist (f : C(Torus2, 𝔤)) : dist (Q f) (Q g) ≤ dist f g := by
    rw [dist_eq_norm, dist_eq_norm]
    have h := (hQ (f - g)).2
    simpa only [ContinuousMap.sub_apply, map_sub, integral_sub (hQ f).1 (hQ g).1, Q] using h
  have hQt : ContinuousAt Q g := Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε, hε, fun f h => (hDist f).trans_lt h⟩
  have hPt := (((ContinuousMap.evalCLM ℝ x).continuous.comp P.continuous).continuousAt
    (x := g)).tendsto.comp hHeat
  have hNear : (fun d : ℝ => P (flatHeatOperator d g) x) =ᶠ[𝓝[>] 0]
      fun d => Q (flatHeatOperator d g) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact hSmooth _ (contDiff_flatHeatOperator_apply (show 0 < d from hd) g)
  exact tendsto_nhds_unique_of_eventuallyEq hPt (hQt.tendsto.comp hHeat) hNear

private theorem scalarDuhamel_hasDerivAt_slices
    {a b : ℝ} (hab : a < b) {v : ℝ → Torus2 → 𝔤}
    (hv : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    ∃ u : ℝ → C(Torus2, 𝔤), Continuous u ∧
      (∀ r ∈ Icc a b, (u r : Torus2 → 𝔤) = v r) ∧
      ∀ r ∈ Ioo a b, ∃ A : C(Torus2, 𝔤),
        HasDerivAt u A r ∧ ∀ x, A x = deriv (fun s => v s x) r := by
  let U : C(Icc a b × Torus2, 𝔤) := ⟨_, continuous_torusLift_slab hv.continuousOn⟩
  let u := IccExtend hab.le U.curry
  have hu : Continuous u := U.curry.continuous.Icc_extend'
  have huval (r : ℝ) (hr : r ∈ Icc a b) : (u r : Torus2 → 𝔤) = v r := by
    rw [show u r = IccExtend hab.le U.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  let d (r : ℝ) (x : Torus2) := derivWithin (fun s => v s x) (Icc a b) r
  have hdC : Continuous (fun z : Icc a b × Torus2 => d z.1 z.2) := by
    apply continuous_torusLift_slab (f := d)
    let W := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
    have hW : UniqueDiffOn ℝ W := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    refine ((ContinuousLinearMap.apply ℝ 𝔤 (1, 0)).continuous.comp_continuousOn
      (hv.continuousOn_fderivWithin hW (by simp))).congr ?_
    rintro ⟨s, y⟩ hs
    have hline : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b) W :=
      fun _ hz => ⟨hz, mem_univ _⟩
    have hcomp := (hv.differentiableOn (by simp) _ hs).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt s hline.hasDerivWithinAt hMap
    exact hcomp.derivWithin (uniqueDiffOn_Icc hab s hs.1)
  let A₀ : C(Icc a b × Torus2, 𝔤) := ⟨_, hdC⟩
  let A := IccExtend hab.le A₀.curry
  have hA : Continuous A := A₀.curry.continuous.Icc_extend'
  have hAval (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) :
      A s x = deriv (fun t => v t x) s := by
    rw [show A s = IccExtend hab.le A₀.curry s from rfl,
      IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  refine ⟨u, hu, huval, fun r hr => ⟨A r, ?_, hAval r hr⟩⟩
  have hPrim := intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable a r)
    hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  refine (hPrim.const_add (u a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  ext x
  let ev : C(Torus2, 𝔤) →L[ℝ] 𝔤 := ContinuousMap.evalCLM ℝ x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (ev.continuous.comp hu).continuousOn (f' := fun s => ev (A s)) (fun s hs => by
      have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans ht.2⟩
      change HasDerivAt (fun q => u q x) (A s x) s
      rw [hAval s hs' x]
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b)
          (Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hz => ⟨hz, mem_univ _⟩
      have hd := (hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        hMap).differentiableOn (by simp) s (Ioo_subset_Icc_self hs')
      exact ((hd.differentiableAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with q hq; exact congrFun (huval q hq) _))
    ((ev.continuous.comp hA).intervalIntegrable a t)
  rw [ev.intervalIntegral_comp_comm (hA.intervalIntegrable a t)] at hFTC
  change ev (∫ s in a..t, A s) = u t x - u a x at hFTC
  change u t x = u a x + ev (∫ s in a..t, A s)
  rw [hFTC]
  abel

private theorem scalarDuhamel_forcing_path
    {L : ℝ → (Torus2 → 𝔤) → Torus2 → 𝔤} {b T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsFundamentalSolOn L T p) (hb : b ≤ T)
    (G : ℝ → C(Torus2, 𝔤)) (hG : Continuous G) :
    ∃ K : ℝ → C(Torus2, 𝔤), ContinuousOn K (Ioo 0 b) ∧
      ∀ r ∈ Ioo 0 b, ∀ x, K r x = ∫ y, p r y b x (G r y) := by
  let J (z : Ioo (0 : ℝ) b × Torus2) (y : Torus2) := p z.1 y b z.2 (G z.1 y)
  have hJ : Continuous (fun z : (Ioo (0 : ℝ) b × Torus2) × Torus2 => J z.1 z.2) := by
    have hK := scalarDuhamel_kernel_continuous hp hb
    have hMap : Continuous (fun z : (Ioo (0 : ℝ) b × Torus2) × Torus2 =>
        (z.1.1, z.2, z.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact (hK.comp hMap).clm_apply (continuous_eval.comp
      ((hG.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        continuous_snd))
  let : LocallyCompactSpace (Ioo (0 : ℝ) b) := isOpen_Ioo.locallyCompactSpace
  have hI : Continuous (fun z : Ioo (0 : ℝ) b × Torus2 => ∫ y, J z y) := by
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
        (f := J) hJ isCompact_univ
  let A : C(Ioo (0 : ℝ) b × Torus2, 𝔤) := ⟨_, hI⟩
  let K (r : ℝ) : C(Torus2, 𝔤) := if hr : r ∈ Ioo 0 b then A.curry ⟨r, hr⟩ else 0
  refine ⟨K, ?_, fun r hr x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    apply A.curry.continuous.congr
    intro r
    change A.curry r = K r
    rw [show K r = A.curry r from dite_eq_left r.property]
  · rw [show K r = A.curry ⟨r, hr⟩ from dite_eq_left hr]
    rfl

private theorem scalarDuhamel_positive_window (S : YMHSetting n 𝔤 V)
    {r b T : ℝ} (hr : 0 < r) (hrb : r < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (hp : IsCovHeatKernel S.bracket T B p)
    (u G K : ℝ → C(Torus2, 𝔤)) (hu : ContinuousOn u (Icc r b)) (hG : ContinuousOn G (Icc r b))
    (hu₂ : ∀ s ∈ Ioo r b, ContDiff ℝ 2 (u s ∘ torusProj))
    (hEq : ∀ s ∈ Ioo r b, ∃ A : C(Torus2, 𝔤),
      HasDerivAt u (A + G s) s ∧ ∀ x, A x = covLap S.bracket (B s) (u s) x)
    (hKI : IntervalIntegrable K volume r b)
    (hK : ∀ s ∈ Ioo 0 b, ∀ x, K s x = ∫ y, p s y b x (G s y)) (x : Torus2) :
    u b x = (∫ y, p r y b x (u r y)) + (∫ s in r..b, K s) x := by
  let D (j : Fin 2) (s : ℝ) := covLapFirstOrder S.bracket.toContinuousBilinearMap (B s) j
  let c (s : ℝ) := covLapDivergencePotential S.bracket.toContinuousBilinearMap (B s)
  have hBs := hB.1.mono (Set.prod_mono
    (show Icc r b ⊆ Ioc 0 T from fun _ hz => ⟨hr.trans_le hz.1, hz.2.trans hb⟩) Subset.rfl)
  let hD (j : Fin 2) :=
    (contDiffOn_covLapFirstOrder_lift S.bracket.toContinuousBilinearMap hBs j).of_le
    (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc := (scalarDuhamel_potential_smooth S hrb hBs).of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let P := liftedHeatEndpointCLM hrb D c
    (fun j => (hD j).of_le (by norm_num)) (hc.of_le (by norm_num))
  have hForce (s : ℝ) (hs : s ∈ Ioo r b) : ∃ A : C(Torus2, 𝔤),
      HasDerivAt u (A + G s) s ∧ ∀ x, A x = torusDivergenceHeatOperator D c s (u s) x := by
    obtain ⟨A, hA, hAx⟩ := hEq s hs
    refine ⟨A, hA, fun x => (hAx x).trans ?_⟩
    exact (scalarDuhamel_operator_eq S
      ((contDiff_torusLift_slice hBs (Ioo_subset_Icc_self hs)).of_le (by simp)) (hu₂ s hs) x).symm
  let w := u b - (P (u r) + ∫ s in r..b, K s)
  let L : C(Torus2, 𝔤) →ₗ[ℝ] ℝ :=
    { toFun := fun z => torusInnerPairing z w
      map_add' := fun v z => by
        simp only [torusInnerPairing, ContinuousMap.add_apply, inner_add_left]
        exact integral_add
          ((v.continuous.inner w.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((z.continuous.inner w.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun k z => by
        simp only [torusInnerPairing, ContinuousMap.smul_apply, real_inner_smul_left,
          integral_const_mul, smul_eq_mul, RingHom.id_apply] }
  have hL (z : C(Torus2, 𝔤)) : ‖L z‖ ≤ (‖w‖ * volume.real (univ : Set Torus2)) * ‖z‖ := by
    have hBound (x : Torus2) : ‖inner ℝ (z x) (w x)‖ ≤ ‖z‖ * ‖w‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (z x) (w x)).trans
        (mul_le_mul (z.norm_coe_le_norm x) (w.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hBound)).trans_eq (by ring)
  let M := L.mkContinuous _ hL
  have hPair : M (u b) - M (P (u r)) = M (∫ s in r..b, K s) := by
    rw [← M.intervalIntegral_comp_comm hKI]
    have h := integral_torusInnerPairing_forced_forward_eq_sub
      hrb D c hD hc u G hu hG hu₂ hForce w
    change torusInnerPairing (u b) w - torusInnerPairing (P (u r)) w = _
    rw [h]
    apply intervalIntegral.integral_congr_Ioo_of_le hrb.le
    intro s hs
    dsimp only
    rw [dite_eq_left hs]
    congr 1
    ext x
    exact (scalarDuhamel_endpoint_eq_kernel S (hr.trans hs.1) hs.2 hb hB hp (G s) x).trans
      (hK s ⟨hr.trans hs.1, hs.2⟩ x).symm
  have hw : torusInnerPairing w w = 0 := by
    change M w = 0
    simp only [w, map_sub, map_add]
    linarith only [hPair]
  have hC : Continuous (fun y => inner ℝ (w y) (w y)) := w.continuous.inner w.continuous
  have hi := hC.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hAe := (integral_eq_zero_iff_of_nonneg (fun _ : Torus2 => real_inner_self_nonneg) hi).mp hw
  have hZero := (hC.ae_eq_iff_eq volume continuous_zero).mp hAe
  have hU : u b = P (u r) + ∫ s in r..b, K s :=
    sub_eq_zero.mp (ContinuousMap.ext fun y => inner_self_eq_zero.mp (congrFun hZero y) : w = 0)
  have hP : P (u r) x = ∫ y, p r y b x (u r y) :=
    scalarDuhamel_endpoint_eq_kernel S hr hrb hb hB hp (u r) x
  rw [hU, ContinuousMap.add_apply, hP]

/-- Internal (L12496–12499, `e:vh_duhamel`, scalar Duhamel representation; Q4). A classical
solution `v` of `∂_t v = Δ_B v + f` on `[a, a + 2]` with `v(a) = 0` and `f` continuous on the
closed slab is `v(t, x) = ∫_a^t ∫ 𝔭_B(s, y; t, x) f(s, y)` for `t ∈ (a, a + 2]`. In the source
`v = curl_B u_h`, `f = curl_B h − 2 ad(∇_B^2 F^{12}) u^2 − 2 ad(∇_B^1 F^{12}) u^1` (the
classical-solution input is `lemma:curl-equation`, #97). Route: copy
`covariantCurvature_variationOfConstants` (`YMFlow/RoughBackgroundCovariantRemainder.lean`) on
`[r, t]`, `r > a`, for the translated flow: the generic pairing identity
`integral_torusInnerPairing_forced_forward_eq_sub` (drift and potential of `covLap` via
`covLap_eq_sum_torusPartial_divergence`) plus a scalar analogue of the private
`curvedSlabEndpoint_apply_eq_kernel`, with the sup bound from
`integrable_and_norm_integral_covHeatKernel_apply_le`; then `r ↓ a` with `‖v(r)‖_∞ → 0`, as in
`covariantCurvature_eq_duhamel_of_zero_initial_limit`. (A route through the backward equation
of `p` would need the terminal delta limit `∫ p(s, ·; t, x) v(s) → v(t, x)` as `s ↑ t`, which
is not on main.) About 300 lines. -/
theorem eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn (S : YMHSetting n 𝔤 V)
    {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a (a + 2) ×ˢ univ))
    {v : ℝ → Torus2 → 𝔤}
    (hv : IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a (a + 2)) v)
    (hv₀ : ∀ x, v a x = 0) :
    ∀ t ∈ Ioc a (a + 2), ∀ x, v t x = ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y) := by
  intro t ht x
  let b := t - a
  have hb : 0 < b := sub_pos.mpr ht.1
  have hb₂ : b ≤ 2 := by dsimp [b]; linarith [ht.2]
  have hShift : MapsTo (fun r : ℝ => a + r) (Icc 0 b) (Icc a (a + 2)) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hB₂ := scalarDuhamel_shifted_background S hB
  have hB' : IsYMFlowOn S (Ioc 0 2) (fun r => B (a + r)) :=
    ⟨hB₂.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB₂.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hv' : IsClassicalSolOn (fun r φ y => covLap S.bracket (B (a + r)) φ y + f (a + r) y)
      (Icc 0 b) (fun r => v (a + r)) := by
    have h := hv.comp_const_add a
    exact ⟨h.1.mono (Set.prod_mono hShift Subset.rfl),
      fun r hr => h.2 r (interior_mono hShift hr)⟩
  obtain ⟨u, hu, huval, huDer⟩ := scalarDuhamel_hasDerivAt_slices (v := fun r => v (a + r)) hb
    (hv'.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  have hF : Continuous (fun z : Icc 0 b × Torus2 => f (a + z.1) z.2) :=
    hf.comp_continuous
      (((continuous_const.add continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hShift z.1.property, mem_univ _⟩)
  let F : C(Icc 0 b × Torus2, 𝔤) := ⟨_, hF⟩
  let G := IccExtend hb.le F.curry
  have hG : Continuous G := F.curry.continuous.Icc_extend'
  have hGval (r : ℝ) (hr : r ∈ Icc 0 b) (y : Torus2) : G r y = f (a + r) y := by
    rw [show G r = IccExtend hb.le F.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  have hu₂ (r : ℝ) (hr : r ∈ Ioo 0 b) : ContDiff ℝ 2 (u r ∘ torusProj) := by
    rw [huval r (Ioo_subset_Icc_self hr)]
    exact (contDiff_torusLift_slice (f := fun s => v (a + s)) hv'.1
      (Ioo_subset_Icc_self hr)).of_le (by simp)
  have hEq (r : ℝ) (hr : r ∈ Ioo 0 b) : ∃ A : C(Torus2, 𝔤),
      HasDerivAt u (A + G r) r ∧ ∀ y, A y = covLap S.bracket (B (a + r)) (u r) y := by
    obtain ⟨A, hA, hAy⟩ := huDer r hr
    refine ⟨A - G r, by simpa only [sub_add_cancel] using hA, fun y => ?_⟩
    rw [ContinuousMap.sub_apply, hAy y, (hv'.2 r (by rwa [interior_Icc]) y).deriv,
      hGval _ (Ioo_subset_Icc_self hr), add_sub_cancel_right, huval _ (Ioo_subset_Icc_self hr)]
  obtain ⟨K, hKc, hK⟩ := scalarDuhamel_forcing_path
    (show IsFundamentalSolOn (fun r => covLap S.bracket (B (a + r))) 2 p from hp) hb₂ G hG
  have hNorm (r : ℝ) (hr : r ∈ Ioo 0 b) (g : C(Torus2, 𝔤)) (y : Torus2) :
      ‖∫ z, p r z b y (g z)‖ ≤ ‖g‖ :=
    (integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
      hB' hp hr.1 hr.2 hb₂ g y).2
  have hKI : IntervalIntegrable K volume 0 b := by
    have hDom := hG.norm.continuousOn.intervalIntegrable_of_Icc (μ := volume) hb.le
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at hDom ⊢
    apply hDom.mono' (hKc.aestronglyMeasurable measurableSet_Ioo)
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => ?_)
    exact (ContinuousMap.norm_le_of_nonempty (K r)).mpr fun y =>
      (congrArg norm (hK r hr y)).trans_le (hNorm r hr (G r) y)
  have hNear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with r h₀ h₁
    exact ⟨h₀, h₁⟩
  have hu₀ : u 0 = 0 := by
    ext y
    simpa only [huval 0 ⟨le_rfl, hb.le⟩, add_zero, ContinuousMap.zero_apply] using hv₀ y
  have hZero : Tendsto (fun r => ∫ y, p r y b x (u r y)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => ‖u r‖) (hNear.mono fun r hr => hNorm r hr (u r) x) ?_
    simpa only [hu₀, norm_zero] using
      (hu.norm.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hPrim : ContinuousOn (fun r => ∫ s in r..b, K s) (Icc 0 b) := by
    rw [← uIcc_of_le hb.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le hb.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hKI.1
  let ev : C(Torus2, 𝔤) →L[ℝ] 𝔤 := ContinuousMap.evalCLM ℝ x
  have hLim := ev.continuous.continuousAt.tendsto.comp
    ((hPrim 0 ⟨le_rfl, hb.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (hNear.mono fun _ hr => Ioo_subset_Icc_self hr))))
  have hSum := hZero.add hLim
  rw [zero_add] at hSum
  have hMatch : (fun _ : ℝ => u b x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r => (∫ y, p r y b x (u r y)) + ev (∫ s in r..b, K s) := by
    filter_upwards [hNear] with r hr
    exact scalarDuhamel_positive_window S hr.1 hr.2 hb₂ hB' hp u G K
      hu.continuousOn hG.continuousOn (fun s hs => hu₂ s ⟨hr.1.trans hs.1, hs.2⟩)
      (fun s hs => hEq s ⟨hr.1.trans hs.1, hs.2⟩) (hKI.mono_set (by
        rw [uIcc_of_le hr.2.le, uIcc_of_le hb.le]
        exact Icc_subset_Icc_left hr.1.le)) hK x
  have hEnd : u b x = ev (∫ s in 0..b, K s) :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hSum hMatch
  have ht' : a + b = t := by dsimp [b]; ring
  rw [show v t x = u b x by rw [huval b ⟨hb.le, le_rfl⟩, ht'], hEnd,
    ← ev.intervalIntegral_comp_comm hKI]
  calc
    _ = ∫ r in 0..b, ∫ y, p r y b x (f (a + r) y) :=
      intervalIntegral.integral_congr_Ioo_of_le hb.le fun r hr => by
        change K r x = _
        simp only [hK r hr, hGval r (Ioo_subset_Icc_self hr)]
    _ = _ := by
      simpa only [add_sub_cancel_left, add_zero, ht'] using
        intervalIntegral.integral_comp_add_left
          (fun s => ∫ y, p (s - a) y b x (f s y)) (a := 0) (b := b) a

/-- Internal (L12501–12507, scalar Duhamel principle for the `curl_B h` part, forward
direction; Q4). For the bracket kernel `p` of `B(a + ·)` and `f` smooth on the closed slab,
`w(t, x) = ∫_a^t ∫ 𝔭_B(s, y; t, x) f(s, y)` is a classical solution of `∂_t w = Δ_B w + f` on
`[a, a + 2]`. Needed for the `curl_B h` part of `e:vh_duhamel` (input `hu` of
`exists_norm_sq_integral_isCovHeatKernel_curl_forcing_le`, with `f = curl_B h`). Route as for
the curvature kernel: a scalar wrapper of `exists_smooth_forcedDivergenceHeatSlab_zero` (drift and
potential of `covLap`), then the scalar representation lemma
`eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn` above. The translated solution
`IsClassicalSolOn.comp_const_add` then feeds the `hu` input of that curl-forcing bound. -/
theorem isClassicalSolOn_duhamel_isCovHeatKernel_bracket_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ)) :
    IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a (a + 2))
      (fun t x => ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y)) := by
  have ha : a < a + 2 := by linarith
  obtain ⟨w, A, hw, hw₀, _, hA⟩ := exists_smooth_forcedDivergenceHeatSlab_zero ha
    (fun j r => covLapFirstOrder S.bracket.toContinuousBilinearMap (B r) j)
    (fun r => covLapDivergencePotential S.bracket.toContinuousBilinearMap (B r)) f
    (contDiffOn_covLapFirstOrder_lift _ hB.1) (scalarDuhamel_potential_smooth S ha hB.1) hf
  have hwC : IsClassicalSolOn (fun r φ y => covLap S.bracket (B r) φ y + f r y) (Icc a (a + 2))
      (fun r y => w r y) := by
    refine ⟨hw, fun r hr x => ?_⟩
    have hr' : r ∈ Ioo a (a + 2) := by simpa only [interior_Icc] using hr
    have hrI : r ∈ Icc a (a + 2) := Ioo_subset_Icc_self hr'
    have hDer := (hA r hrI).1.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt r hDer
    apply hEval.congr_deriv
    change A r x = covLap S.bracket (B r) (w r) x + f r x
    rw [(hA r hrI).2, scalarDuhamel_operator_eq S
      ((contDiff_torusLift_slice hB.1 hrI).of_le (by simp))
      ((contDiff_torusLift_slice (f := fun s y => w s y) hw hrI).of_le (by simp))]
  have hf' : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a (a + 2) ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_torusLift_slab hf.continuousOn).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have heq := eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn S hB hp hf' hwC
    (fun x => by rw [hw₀, ContinuousMap.zero_apply])
  have hOn (r : ℝ) (hr : r ∈ Icc a (a + 2)) (x : Torus2) :
      (∫ s in a..r, ∫ y, p (s - a) y (r - a) x (f s y)) = w r x := by
    rcases hr.1.eq_or_lt with he | he
    · subst r
      simp [hw₀]
    · exact (heq r ⟨he, hr.2⟩ x).symm
  refine ⟨hw.congr (fun z hz => hOn z.1 hz.1 (torusProj z.2)), fun r hr x => ?_⟩
  have hr' : r ∈ Ioo a (a + 2) := by simpa only [interior_Icc] using hr
  change HasDerivAt (fun t => ∫ s in a..t, ∫ y, p (s - a) y (t - a) x (f s y))
    (covLap S.bracket (B r) (fun y => ∫ s in a..r, ∫ z, p (s - a) z (r - a) y (f s z)) x +
      f r x) r
  rw [show (fun y => ∫ s in a..r, ∫ z, p (s - a) z (r - a) y (f s z)) = w r from
    funext (hOn r (Ioo_subset_Icc_self hr'))]
  exact (hwC.2 r hr x).congr_of_eventuallyEq
    (by filter_upwards [Icc_mem_nhds hr'.1 hr'.2] with s hs; exact hOn s hs x)

/-- Internal (L12496–12499, `e:vh_duhamel`, splitting the forcing). For `f` continuous on the
closed slab, each slice `y ↦ 𝔭_B(s, y; t, x) f(s, y)` is integrable for `s ∈ (a, t)` and
`s ↦ ∫ 𝔭_B(s, y; t, x) f(s, y) dy` is interval integrable on `[a, t]`. Extracted from the
proof of `eq_duhamel_isCovHeatKernel_bracket_shift_of_isClassicalSolOn`. -/
theorem integrable_intervalIntegrable_isCovHeatKernel_bracket_shift (S : YMHSetting n 𝔤 V)
    {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a (a + 2) ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc a (a + 2)) (x : Torus2) :
    (∀ s ∈ Ioo a t, Integrable (fun y => p (s - a) y (t - a) x (f s y))) ∧
      IntervalIntegrable (fun s => ∫ y, p (s - a) y (t - a) x (f s y)) volume a t := by
  have hb : 0 < t - a := sub_pos.mpr ht.1
  have hb₂ : t - a ≤ 2 := by linarith [ht.2]
  have hShift : MapsTo (fun r : ℝ => a + r) (Icc 0 (t - a)) (Icc a (a + 2)) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hB₂ := scalarDuhamel_shifted_background S hB
  have hB' : IsYMFlowOn S (Ioc 0 2) (fun r => B (a + r)) :=
    ⟨hB₂.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB₂.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  refine ⟨fun s hs => ?_, ?_⟩
  · have hsI : s ∈ Icc a (a + 2) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    let g : C(Torus2, 𝔤) := ⟨f s, hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hsI, mem_univ y⟩)⟩
    exact (integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
      hB' hp (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) hb₂ g x).1
  have hF : Continuous (fun z : Icc 0 (t - a) × Torus2 => f (a + z.1) z.2) :=
    hf.comp_continuous
      (((continuous_const.add continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hShift z.1.property, mem_univ _⟩)
  let F : C(Icc 0 (t - a) × Torus2, 𝔤) := ⟨_, hF⟩
  let G := IccExtend hb.le F.curry
  have hG : Continuous G := F.curry.continuous.Icc_extend'
  have hGval (r : ℝ) (hr : r ∈ Icc 0 (t - a)) (y : Torus2) : G r y = f (a + r) y := by
    rw [show G r = IccExtend hb.le F.curry r from rfl, IccExtend_of_mem _ _ hr]
    rfl
  obtain ⟨K, hKc, hK⟩ := scalarDuhamel_forcing_path
    (show IsFundamentalSolOn (fun r => covLap S.bracket (B (a + r))) 2 p from hp) hb₂ G hG
  have hShifted : IntervalIntegrable (fun r => ∫ y, p r y (t - a) x (f (a + r) y))
      volume 0 (t - a) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
    refine IntegrableOn.congr_fun (f := fun r => K r x) ?_ (fun r hr => by
      simp only [hK r hr x, hGval r (Ioo_subset_Icc_self hr)]) measurableSet_Ioo
    have hDom := hG.norm.continuousOn.intervalIntegrable_of_Icc (μ := volume) hb.le
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at hDom
    refine hDom.mono' (((ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn hKc)
      |>.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => ?_)
    exact (congrArg norm (hK r hr x)).trans_le
      ((integrable_and_norm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
        hB' hp hr.1 hr.2 hb₂ (G r) x).2)
  simpa only [zero_add, add_sub_cancel, sub_add_cancel] using hShifted.comp_sub_right a

end YangMillsGlobal

end
