/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
public import YangMillsGlobal.Heat.PositiveTimeParametrix
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.YMFlow.DeTurck.Equation
import YangMillsGlobal.YMFlow.DeTurck.Nonlinear

/-! # Rough DeTurck difference from time zero -/

public section

namespace YangMillsGlobal.Proofs.RoughDeTurckResearch

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem negHolderNorm_sub_tendsto_of_common_trace {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (W V : ℝ → TestDual E)
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hV : IsContNegHolderOn (-κ) (Icc 0 T) V)
    (hEq : W 0 = V 0) :
    Tendsto (fun s => negHolderNorm (-κ) (W s - V s)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  have hα := neg_lt_zero.mpr hκ
  have hZ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hMono : 𝓝[Ioc (0 : ℝ) T] 0 ≤ 𝓝[Icc 0 T] 0 := nhdsWithin_mono _ Ioc_subset_Icc_self
  have hAdd := ((hW.2 0 hZ).mono_left hMono).add ((hV.2 0 hZ).mono_left hMono)
  simp only [zero_add] at hAdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAdd
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with s hs
  have hA := (hW.1 s (Ioc_subset_Icc_self hs)).1.sub (hW.1 0 hZ).1
  have hB := (hV.1 s (Ioc_subset_Icc_self hs)).1.sub (hV.1 0 hZ).1
  rw [show W s - V s = (W s - W 0) + -(V s - V 0) by rw [hEq]; abel]
  exact (negHolderNorm_add_le_of_isDistribution hα hA hB.neg).trans_eq
    (by rw [negHolderNorm_neg])

private theorem tendsto_flatHeatEvolution_zeroTrace {κ T t : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Ioc 0 (min T 1)) (u : ℝ → C(Torus2, E))
    (W : ℝ → TestDual E) (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (u s))
    (hTrace : Tendsto (fun s => negHolderNorm (-κ) (W s)) (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    Tendsto (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (u s))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  let p := (t / 2) ^ (κ / 2)
  have hp : 0 < p := Real.rpow_pos_of_pos (half_pos ht.1) _
  have hB : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), ENNReal.ofReal p *
      ‖flatHeatEvolution (Real.toNNReal (t - s)) (u s)‖ₑ ≤ negHolderNorm (-κ) (W s) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ht.1))] with s hs hsLag
    change s < t / 2 at hsLag
    have hLag : t - s ∈ Ioc (0 : ℝ) 1 := by
      exact ⟨by linarith only [ht.1, hsLag], (sub_le_self _ hs.1.le).trans
        (ht.2.trans (min_le_right _ _))⟩
    have hpLag : p ≤ (t - s) ^ (κ / 2) :=
      Real.rpow_le_rpow (half_pos ht.1).le (by linarith only [hsLag]) (half_pos hκ).le
    rw [ContinuousMap.enorm_eq_iSup_enorm, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [flatHeatEvolution_eq_heatFlow hLag.1 (u s) (hRep s hs)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hpLag) le_rfl).trans ?_
    have hW := (hRep s hs).isDistribution (integrable_of_continuous_torus (u s).continuous)
    simpa only [neg_neg] using le_negHolderNorm_of_isDistribution (neg_lt_zero.mpr hκ) hW hLag x
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hCut : (0 : ℝ≥0∞) < ENNReal.ofReal (p * ε) := ENNReal.ofReal_pos.mpr (mul_pos hp hε)
  filter_upwards [hB, (tendsto_order.1 hTrace).2 _ hCut] with s hs hSmall
  rw [dist_zero_right]
  have hLt := hs.trans_lt hSmall
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hp.le] at hLt
  exact lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hp hε)).mp hLt) hp.le

private theorem flatHeatEvolutionPartial_comp_flatHeat (j : Fin 2) (a b : ℝ≥0)
    (ha : (0 : ℝ) < a) (f : C(Torus2, E)) :
    flatHeatEvolutionPartial j a (flatHeatEvolution b f) =
      flatHeatEvolutionPartial j (↑(a + b) : ℝ) f := by
  have hpos : (0 : ℝ) < ↑(a + b) := by
    rw [NNReal.coe_add]
    exact add_pos_of_pos_of_nonneg ha b.property
  ext x
  rw [flatHeatEvolutionPartial_eq_torusPartial j ha,
    flatHeatEvolutionPartial_eq_torusPartial j hpos, flatHeatEvolution_add]

/-- The common negative Hölder trace removes both the value and the first-coordinate
derivative of the restarted initial term at any fixed positive observation time. -/
theorem tendsto_flatHeat_restart_sub_of_common_negHolder_trace {κ T t : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Ioc 0 (min T 1)) (u v : ℝ → C(Torus2, E)) (W V : ℝ → TestDual E)
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hV : IsContNegHolderOn (-κ) (Icc 0 T) V) (h0 : W 0 = V 0)
    (hWu : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (u s))
    (hVv : ∀ s ∈ Ioc 0 T, IsRepresentedBy (V s) (v s)) :
    Tendsto (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (u s - v s))
      (𝓝[Ioc 0 T] 0) (𝓝 0) ∧
    ∀ j : Fin 2, Tendsto (fun s => flatHeatEvolutionPartial j (t - s) (u s - v s))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  have hT : 0 < T := ht.1.trans_le (ht.2.trans (min_le_left _ _))
  let w (s : ℝ) := u s - v s
  let Z (s : ℝ) := W s - V s
  have hRep (s : ℝ) (hs : s ∈ Ioc 0 T) : IsRepresentedBy (Z s) (w s) :=
    (hWu s hs).sub (hVv s hs) (integrable_of_continuous_torus (u s).continuous)
      (integrable_of_continuous_torus (v s).continuous)
  have hTrace := negHolderNorm_sub_tendsto_of_common_trace hκ hT.le W V hW hV h0
  refine ⟨tendsto_flatHeatEvolution_zeroTrace hκ ht w Z hRep hTrace, fun j => ?_⟩
  have hHalf : t / 2 ∈ Ioc 0 (min T 1) := ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩
  have h := tendsto_flatHeatEvolution_zeroTrace hκ hHalf w Z hRep hTrace
  let a := Real.toNNReal (t / 2)
  let L := flatHeatEvolutionPartial (E := E) j (t / 2)
  have hL : Tendsto (fun s => L (flatHeatEvolution (Real.toNNReal (t / 2 - s)) (w s)))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using L.continuous.continuousAt.tendsto.comp h
  apply hL.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ht.1))] with s hs
  change s < t / 2 at hs
  let b := Real.toNNReal (t / 2 - s)
  have ha : (a : ℝ) = t / 2 := Real.coe_toNNReal _ (half_pos ht.1).le
  have hb : (b : ℝ) = t / 2 - s := Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)
  have hpos : (0 : ℝ) < a := ha.symm ▸ half_pos ht.1
  have hsum : (↑(a + b) : ℝ) = t - s := by rw [NNReal.coe_add, ha, hb]; ring
  have hsplit := flatHeatEvolutionPartial_comp_flatHeat j a b hpos (w s)
  rw [ha, hsum] at hsplit
  exact hsplit


omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The continuous spatial value of a path, with zero as an off-domain value. -/
@[expose] noncomputable def roughDeTurckPathSlice (f : ℝ → Torus2 → E) (s : ℝ) :
    C(Torus2, E) := by
  classical
  exact if hf : Continuous (f s) then ⟨f s, hf⟩ else 0

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem roughDeTurckPathSlice_apply {f : ℝ → Torus2 → E} {s : ℝ} (hf : Continuous (f s))
    (x : Torus2) : roughDeTurckPathSlice f s x = f s x := by
  rw [roughDeTurckPathSlice, dite_eq_left hf]
  rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem rough_slice_continuousOn {a b : ℝ} {f : ℝ → Torus2 → E}
    (hf : Continuous (fun v : Icc a b × Torus2 => f v.1 v.2)) :
    ContinuousOn (roughDeTurckPathSlice f) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let H : C(Icc a b × Torus2, E) := ⟨_, hf⟩
  apply H.curry.continuous.congr
  intro s
  apply ContinuousMap.ext
  intro x
  exact (roughDeTurckPathSlice_apply (H.curry s).continuous x).symm

variable {𝔤 V : Type*} {n : ℕ}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
/-- A coordinate component commutes with the spatial torus partial derivative. -/
theorem torusPartial_oneForm_component {u : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y i) x = torusPartial j u x i := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hud := hu.differentiable (by simp) y
  have h := P.hasFDerivAt.comp y hud.hasFDerivAt
  change HasFDerivAt ((fun z => u z i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud, h.fderiv]
  rfl

/-- The quadratic forcing uses one value and one spatial derivative. The
cubic forcing uses three values. -/
theorem norm_deturckNonlinear_le_value_gradient
    (S : YMHSetting n 𝔤 V) {u : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (x : Torus2)
    {M₀ M₁ : ℝ} (h₀ : ‖u x‖ ≤ M₀) (h₁ : ∀ j, ‖torusPartial j u x‖ ≤ M₁) :
    ‖deturckNonlinear S u x‖ ≤
      12 * ‖S.bracket.toContinuousBilinearMap‖ * M₀ * M₁ +
        4 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * M₀ ^ 3 := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  let D := 3 * C * M₀ * M₁ + C ^ 2 * M₀ ^ 3
  have hM₀ := (norm_nonneg _).trans h₀
  have hM₁ := (norm_nonneg _).trans (h₁ 0)
  have hD : 0 ≤ D := by dsimp only [D, C]; positivity
  have hV (j : Fin 2) : ‖u x j‖ ≤ M₀ := (PiLp.norm_apply_le (u x) j).trans h₀
  have hP (j i : Fin 2) : ‖torusPartial j (fun y => u y i) x‖ ≤ M₁ := by
    rw [torusPartial_oneForm_component hu]
    exact (PiLp.norm_apply_le (torusPartial j u x) i).trans (h₁ j)
  have hBracket {v w : 𝔤} {a b : ℝ} (hv : ‖v‖ ≤ a) (hw : ‖w‖ ≤ b) :
      ‖S.bracket v w‖ ≤ C * a * b :=
    (S.bracket.toContinuousBilinearMap.le_opNorm₂ v w).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hv hC) hw (norm_nonneg _)
        (mul_nonneg hC ((norm_nonneg _).trans hv)))
  have hComp (i : Fin 2) : ‖deturckNonlinear S u x i‖ ≤ 2 * D := by
    change ‖∑ j : Fin 2, ((2 : ℝ) • S.bracket (u x j) (torusPartial j (fun y => u y i) x) -
      S.bracket (u x j) (torusPartial i (fun y => u y j) x) +
      S.bracket (u x j) (S.bracket (u x j) (u x i)))‖ ≤ _
    calc
      _ ≤ ∑ j : Fin 2, ‖(2 : ℝ) • S.bracket (u x j) (torusPartial j (fun y => u y i) x) -
          S.bracket (u x j) (torusPartial i (fun y => u y j) x) +
          S.bracket (u x j) (S.bracket (u x j) (u x i))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, D := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hq := hBracket (hV j) (hP j i)
        have hq' := hBracket (hV j) (hP i j)
        have hc := hBracket (hV j) (hBracket (hV j) (hV i))
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num)) hq') hc)
          |>.trans_eq (by dsimp only [D]; ring)
      _ = 2 * D := by simp [two_mul]
  calc
    _ ≤ 4 * D := by
      apply (sq_le_sq₀ (norm_nonneg (deturckNonlinear S u x))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hD)).mp
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hbound (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (hComp i) 2
      nlinarith only [hbound 0, hbound 1, sq_nonneg D]
    _ = _ := by dsimp only [D, C]; ring

private noncomputable abbrev slabLift {W : Type*} (u : ℝ → Torus2 → W)
    (q : ℝ × (Fin 2 → ℝ)) : W := u q.1 (torusProj q.2)

private theorem continuous_detForcing_slab (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {u : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : ContDiffOn ℝ 1 (slabLift u) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => deturckNonlinear S (u p.1) p.2) := by
  let J := torusC1SlabOfContDiffOn hab (f := u) hu
  let F (r : Icc a b) := deturckNonlinearC1 S (J r)
  have hF : Continuous F := (continuous_deturckNonlinearC1 S).comp J.continuous
  have hComp : Continuous (fun p : Icc a b × Torus2 => F p.1 p.2) :=
    continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)
  apply hComp.congr
  intro p
  change deturckNonlinearC1 S (J p.1) p.2 = _
  rw [deturckNonlinearC1_apply]
  have hJ : ((J p.1).1.1 : Torus2 → OneFormVal 𝔤) = u p.1 :=
    funext (torusC1SlabOfContDiffOn_apply hab hu p.1)
  rw [hJ]

omit [CompleteSpace E] in
private theorem continuous_flatLap_slab {a b : ℝ} (hab : a < b) {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ 2 (slabLift u) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => flatLap (u p.1) p.2) := by
  have hTerm (j : Fin 2) :
      Continuous (fun p : Icc a b × Torus2 => torusPartial j (torusPartial j (u p.1)) p.2) := by
    have h₁ := contDiffOn_torusPartial_lift (f := u) hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hu) j
    exact continuous_torusLift_slab (f := fun s => torusPartial j (torusPartial j (u s)))
      (contDiffOn_torusPartial_lift (f := fun s => torusPartial j (u s)) hab (m := 0)
        (by simpa only [zero_add] using h₁) j).continuousOn
  exact continuous_finsetSum _ (fun j _ => hTerm j)

private theorem slab_hasDerivAt_continuousMap {P D : ℝ → C(Torus2, E)} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hD : Continuous D)
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => P s x) (D r x) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt P (D r) r := by
  have hp := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable a r)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  refine (hp.const_add (P a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hc := ev.continuous.comp_continuousOn (hP.mono (Icc_subset_Icc_right ht.2.le))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc
    (fun q hq => hd q ⟨hq.1, hq.2.trans ht.2⟩ x)
    ((ev.continuous.comp hD).intervalIntegrable a t)
  change (∫ q in a..t, ev (D q)) = P t x - P a x at hi
  rw [ev.intervalIntegral_comp_comm (hD.intervalIntegrable a t)] at hi
  change P t x = P a x + ev (∫ q in a..t, D q)
  rw [hi]
  abel

private theorem deturck_forcing_and_restart
    (S : YMHSetting n 𝔤 V) {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U) :
    let u := roughDeTurckPathSlice U
    let F := roughDeTurckPathSlice (fun s => deturckNonlinear S (U s))
    ContinuousOn F (Icc a t) ∧
      u t = flatHeatEvolution (Real.toNNReal (t - a)) (u a) +
        ∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s) := by
  intro u F
  have hSlab : ContDiffOn ℝ (⊤ : ℕ∞) (slabLift U) (Icc a t ×ˢ univ) :=
    hU.1.mono (fun _ h => ⟨⟨ha.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hUc := continuous_torusLift_slab (f := U) hSlab.continuousOn
  have hFc := continuous_detForcing_slab S hat (u := U) (hSlab.of_le (by simp))
  have hF : ContinuousOn F (Icc a t) := rough_slice_continuousOn hFc
  have hu : ContinuousOn u (Icc a t) := rough_slice_continuousOn hUc
  have hUval (s : ℝ) (hs : s ∈ Icc a t) : (u s : Torus2 → OneFormVal 𝔤) = U s :=
    funext (roughDeTurckPathSlice_apply
      (continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice (f := U) hSlab hs).continuous))
  have hFval (s : ℝ) (hs : s ∈ Icc a t) :
      (F s : Torus2 → OneFormVal 𝔤) = deturckNonlinear S (U s) := by
    have hc : Continuous (deturckNonlinear S (U s)) :=
      hFc.comp ((continuous_const (y := (⟨s, hs⟩ : Icc a t))).prodMk continuous_id)
    exact funext (roughDeTurckPathSlice_apply hc)
  let L (s : ℝ) (x : Torus2) := flatLap (U s) x + deturckNonlinear S (U s) x
  have hLc : Continuous (fun q : Icc a t × Torus2 => L q.1 q.2) :=
    (continuous_flatLap_slab hat (u := U) (hSlab.of_le (by simp))).add hFc
  let D₀ := (⟨_, hLc⟩ : C(Icc a t × Torus2, OneFormVal 𝔤)).curry
  let D := IccExtend hat.le D₀
  have hD : Continuous D := D₀.continuous.Icc_extend'
  have hDval (s : ℝ) (hs : s ∈ Icc a t) (x : Torus2) : D s x = L s x := by
    rw [show D = IccExtend hat.le D₀ from rfl, IccExtend_of_mem _ _ hs]
    rfl
  have hsp (s : ℝ) (hs : s ∈ Ioo a t) : ContDiff ℝ 2 (u s ∘ torusProj) := by
    rw [hUval s (Ioo_subset_Icc_self hs)]
    exact (contDiff_torusLift_slice (f := U) hSlab (Ioo_subset_Icc_self hs)).of_le (by simp)
  have hd (s : ℝ) (hs : s ∈ Ioo a t) (x : Torus2) :
      HasDerivAt (fun r => u r x) (D s x) s := by
    have hsi : s ∈ interior (Ioc 0 T) := by
      rw [interior_Ioc]; exact ⟨ha.trans hs.1, hs.2.trans_le ht⟩
    have h := hU.2 s hsi x
    have hN := deturckRhs_eq_flatLap_add_nonlinear S
      ((contDiff_torusLift_slice (f := U) hSlab (Ioo_subset_Icc_self hs)).of_le (by simp)) x
    rw [hN] at h
    rw [hDval s (Ioo_subset_Icc_self hs)]
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact congrFun (hUval r (Ioo_subset_Icc_self hr)) x
  refine ⟨hF, flatHeatEvolution_duhamel hat.le hu hF
    (fun s hs => slab_hasDerivAt_continuousMap hu hD hd hs) hsp (fun s hs x => ?_)⟩
  rw [hDval s (Ioo_subset_Icc_self hs), hUval s (Ioo_subset_Icc_self hs),
    hFval s (Ioo_subset_Icc_self hs)]
  rfl

private theorem isDeTurckOn_slice_smooth
    (S : YMHSetting n 𝔤 V) {T : ℝ} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ContDiff ℝ (⊤ : ℕ∞) (U s ∘ torusProj) :=
  contDiff_torusLift_slice (f := U) hU.1 hs

/-- The DeTurck forcing is continuous on every positive-time spatial slice. -/
theorem isDeTurckOn_nonlinear_slice_continuous
    (S : YMHSetting n 𝔤 V) {T : ℝ} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    Continuous (deturckNonlinear S (U s)) := by
  have hs₂ : s / 2 < s := half_lt_self hs.1
  have hSlab : ContDiffOn ℝ 1 (slabLift U) (Icc (s / 2) s ×ˢ univ) :=
    (hU.1.of_le (by simp)).mono (fun _ h =>
      ⟨⟨(half_pos hs.1).trans_le h.1.1, h.1.2.trans hs.2⟩, h.2⟩)
  let s₀ : Icc (s / 2) s := ⟨s, hs₂.le, le_rfl⟩
  have h := continuous_detForcing_slab S hs₂ (u := U) hSlab
  exact h.comp ((continuous_const (y := s₀)).prodMk continuous_id)

private theorem isDeTurckOn_nonlinear_path_continuous
    (S : YMHSetting n 𝔤 V) {T : ℝ} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) :
    ContinuousOn (roughDeTurckPathSlice (fun s => deturckNonlinear S (U s))) (Ioc 0 T) := by
  intro s hs
  have hs₂ : s / 2 < s := half_lt_self hs.1
  have h := (deturck_forcing_and_restart S (half_pos hs.1) (hs₂.trans_le hs.2) le_rfl hU).1
  have hMem : Icc (s / 2) T ∈ 𝓝[Ioc 0 T] s := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs₂)] with r hr hrl
    exact ⟨hrl.le, hr.2⟩
  exact (h s ⟨hs₂.le, hs.2⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hMem))

/-- Remove a real power weight at a strictly positive time. -/
theorem unweight_rpow {s a M d : ℝ} (hs : 0 < s) (h : s ^ a * d ≤ M) :
    d ≤ M * s ^ (-a) := by
  have hp := Real.rpow_pos_of_pos hs a
  have hh := (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using h)
  simpa only [div_eq_mul_inv, Real.rpow_neg hs.le] using hh

/-- The two integrable forcing exponents of the rough DeTurck class. -/
theorem isDeTurckOn_weighted_nonlinear_bound
    (S : YMHSetting n 𝔤 V) {κ T M₀ M₁ : ℝ} (hT : 0 < T)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U)
    (h₀ : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ M₀)
    (h₁ : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U s) x‖ ≤ M₁) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s ∈ Ioc 0 T,
      ‖roughDeTurckPathSlice (fun r => deturckNonlinear S (U r)) s‖ ≤
        A * s ^ (-(1 + 2 * κ) / 2) + B * s ^ (-(3 * κ) / 2) := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  have hM₀ : 0 ≤ M₀ := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (h₀ T ⟨hT, le_rfl⟩ 0)
  have hM₁ : 0 ≤ M₁ := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (h₁ T ⟨hT, le_rfl⟩ 0 0)
  refine ⟨12 * C * M₀ * M₁, 4 * C ^ 2 * M₀ ^ 3, by positivity, by positivity, ?_⟩
  intro s hs
  have hPos : 0 ≤ (12 * C * M₀ * M₁) * s ^ (-(1 + 2 * κ) / 2) +
      (4 * C ^ 2 * M₀ ^ 3) * s ^ (-(3 * κ) / 2) :=
    add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _))
  apply (ContinuousMap.norm_le _ hPos).mpr
  intro x
  rw [roughDeTurckPathSlice_apply (isDeTurckOn_nonlinear_slice_continuous S hU hs)]
  calc
    _ ≤ 12 * C * (M₀ * s ^ (-(κ / 2))) * (M₁ * s ^ (-((1 + κ) / 2))) +
        4 * C ^ 2 * (M₀ * s ^ (-(κ / 2))) ^ 3 := norm_deturckNonlinear_le_value_gradient S
      ((isDeTurckOn_slice_smooth S hU hs).of_le (by simp)) x
      (unweight_rpow hs.1 (h₀ s hs x)) (fun j => unweight_rpow hs.1 (h₁ s hs x j))
    _ = _ := by
      have he₀ : s ^ (-(κ / 2)) * s ^ (-((1 + κ) / 2)) = s ^ (-(1 + 2 * κ) / 2) := by
        rw [← Real.rpow_add hs.1]
        congr 1
        ring
      have he₁ : (s ^ (-(κ / 2))) ^ (3 : ℕ) = s ^ (-(3 * κ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
        congr 1
        norm_num
        ring
      rw [mul_pow, ← he₀, ← he₁]
      ring

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_of_rpow_difference_bound {t p q A B : ℝ} (ht : 0 < t)
    (hp : -1 < p) (hq : -1 < q)
    {f : ℝ → E} (hf : ContinuousOn f (Ioo 0 t))
    (hbound : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ A * s ^ p + B * s ^ q) :
    IntervalIntegrable f volume 0 t := by
  let g (s : ℝ) := A * s ^ p + B * s ^ q
  have hG : IntervalIntegrable g volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' hp).const_mul A).add
      ((intervalIntegral.intervalIntegrable_rpow' hq).const_mul B)
  have hG' := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hG
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr
  refine Integrable.mono hG' (hf.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  exact (hbound s hs).trans (Real.le_norm_self _)

omit [CompleteSpace E] in
private theorem tendsto_restartIntegral {T t : ℝ} (ht : 0 < t)
    {f : ℝ → E} (hI : IntervalIntegrable f volume 0 t) :
    Tendsto (fun r => ∫ s in r..t, f s) (𝓝[Ioc 0 T] 0) (𝓝 (∫ s in 0..t, f s)) := by
  have hC : ContinuousOn (fun r => ∫ s in r..t, f s) (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le ht.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hI.1
  have he : Icc (0 : ℝ) t ∈ 𝓝[Ioc 0 T] (0 : ℝ) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r hr hrt
    exact ⟨hr.1.le, hrt.le⟩
  exact (hC 0 ⟨le_rfl, ht.le⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr he))

private theorem norm_apply_flatHeat_le (t : ℝ≥0) (f : C(Torus2, E)) :
    ‖flatHeatEvolution t f‖ ≤ ‖f‖ := by
  let K : C(Torus2, E) →L[ℝ] C(Torus2, E) := flatHeatEvolution t
  have hK : ‖K‖ ≤ 1 := norm_flatHeatEvolution_le_one (E := E) t
  change ‖K f‖ ≤ ‖f‖
  exact (K.le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hK (norm_nonneg f)).trans_eq (one_mul _))

omit [CompleteSpace E] in
private theorem eq_integral_from_zero_of_restarts {T t : ℝ}
    (hT : 0 < T) (ht : 0 < t) {F I : ℝ → E} {X : E}
    (hF : IntervalIntegrable F volume 0 t)
    (hI : Tendsto I (𝓝[Ioc 0 T] 0) (𝓝 0))
    (hR : ∀ r ∈ Ioo 0 t, X = I r + ∫ s in r..t, F s) :
    X = ∫ s in 0..t, F s := by
  have hLimit := hI.add (tendsto_restartIntegral (T := T) ht hF)
  rw [zero_add] at hLimit
  have hEqNear : (fun r => I r + ∫ s in r..t, F s) =ᶠ[𝓝[Ioc 0 T] 0] (fun _ => X) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r hr hrt
    exact (hR r ⟨hr.1, hrt⟩).symm
  let hNonempty : NeBot (𝓝[Ioc (0 : ℝ) T] 0) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioc hT.ne]
    exact ⟨le_rfl, hT.le⟩)
  exact tendsto_nhds_unique tendsto_const_nhds (hLimit.congr' hEqNear)

private theorem deturck_difference_positive_restart
    (S : YMHSetting n 𝔤 V) {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U') :
    let u := roughDeTurckPathSlice U
    let u' := roughDeTurckPathSlice U'
    let F := roughDeTurckPathSlice (fun s => deturckNonlinear S (U s))
    let F' := roughDeTurckPathSlice (fun s => deturckNonlinear S (U' s))
    u t - u' t = flatHeatEvolution (Real.toNNReal (t - a)) (u a - u' a) +
      ∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s - F' s) := by
  intro u u' F F'
  obtain ⟨hF, h⟩ := deturck_forcing_and_restart S ha hat ht hU
  obtain ⟨hF', h'⟩ := deturck_forcing_and_restart S ha hat ht hU'
  have hi := intervalIntegrable_flatHeatEvolution_delay
    (uIcc_of_le hat.le ▸ hF)
  have hi' := intervalIntegrable_flatHeatEvolution_delay
    (uIcc_of_le hat.le ▸ hF')
  change u t = _ at h
  change u' t = _ at h'
  rw [h, h']
  simp_rw [map_sub]
  rw [intervalIntegral.integral_sub hi hi']
  abel

private theorem deturck_trace_difference_value_tendsto
    (S : YMHSetting n 𝔤 V) {κ T t : ℝ} (hκ : 0 < κ) (ht : t ∈ Ioc 0 (min T 1))
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    {W W' : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hW' : IsContNegHolderOn (-κ) (Icc 0 T) W') (hEq : W 0 = W' 0)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (U s))
    (hRep' : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W' s) (U' s)) :
    let u := roughDeTurckPathSlice U
    let u' := roughDeTurckPathSlice U'
    Tendsto (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (u s - u' s))
      (𝓝[Ioc 0 T] 0) (𝓝 0) ∧
    ∀ j : Fin 2, Tendsto (fun s => flatHeatEvolutionPartial j (t - s) (u s - u' s))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  intro u u'
  have hR (s : ℝ) (hs : s ∈ Ioc 0 T) : IsRepresentedBy (W s) (u s) := by
    have hc := continuous_of_continuous_comp_torusProj (isDeTurckOn_slice_smooth S hU hs).continuous
    rw [show (u s : Torus2 → OneFormVal 𝔤) = U s from funext (roughDeTurckPathSlice_apply hc)]
    exact hRep s hs
  have hR' (s : ℝ) (hs : s ∈ Ioc 0 T) : IsRepresentedBy (W' s) (u' s) := by
    have hc := continuous_of_continuous_comp_torusProj
      (isDeTurckOn_slice_smooth S hU' hs).continuous
    rw [show (u' s : Torus2 → OneFormVal 𝔤) = U' s from funext (roughDeTurckPathSlice_apply hc)]
    exact hRep' s hs
  exact tendsto_flatHeat_restart_sub_of_common_negHolder_trace hκ ht u u' W W' hW hW' hEq hR hR'

private theorem deturck_difference_weighted_forcing
    (S : YMHSetting n 𝔤 V) {κ T M₀ M₁ M₀' M₁' : ℝ} (hT : 0 < T)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    (h₀ : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ M₀)
    (h₁ : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U s) x‖ ≤ M₁)
    (h₀' : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ M₀')
    (h₁' : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U' s) x‖ ≤ M₁') :
    let F := fun s => roughDeTurckPathSlice (fun r => deturckNonlinear S (U r)) s -
      roughDeTurckPathSlice (fun r => deturckNonlinear S (U' r)) s
    ContinuousOn F (Ioc 0 T) ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s ∈ Ioc 0 T,
        ‖F s‖ ≤ A * s ^ (-(1 + 2 * κ) / 2) + B * s ^ (-(3 * κ) / 2) := by
  intro F
  obtain ⟨A, B, hA, hB, hF⟩ := isDeTurckOn_weighted_nonlinear_bound S hT hU h₀ h₁
  obtain ⟨A', B', hA', hB', hF'⟩ := isDeTurckOn_weighted_nonlinear_bound S hT hU' h₀' h₁'
  refine ⟨(isDeTurckOn_nonlinear_path_continuous S hU).sub
    (isDeTurckOn_nonlinear_path_continuous S hU'), A + A', B + B',
    add_nonneg hA hA', add_nonneg hB hB', ?_⟩
  intro s hs
  have h := (norm_sub_le _ _).trans (add_le_add (hF s hs) (hF' s hs))
  change ‖F s‖ ≤ (A + A') * s ^ (-(1 + 2 * κ) / 2) + (B + B') * s ^ (-(3 * κ) / 2)
  rw [add_mul, add_mul]
  linarith only [h]

/-- Time-zero value Duhamel formula for the difference of two classical
positive-time DeTurck solutions in the weighted first-jet class. -/
theorem isDeTurckOn_difference_duhamel_from_zero
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    {W W' : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hW' : IsContNegHolderOn (-κ) (Icc 0 T) W') (hEq : W 0 = W' 0)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (U s))
    (hRep' : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W' s) (U' s))
    {M₀ M₁ M₀' M₁' : ℝ}
    (h₀ : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ M₀)
    (h₁ : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U s) x‖ ≤ M₁)
    (h₀' : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ M₀')
    (h₁' : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U' s) x‖ ≤ M₁')
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    let F := fun s => roughDeTurckPathSlice (fun r => deturckNonlinear S (U r)) s -
      roughDeTurckPathSlice (fun r => deturckNonlinear S (U' r)) s
    IntervalIntegrable (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (F s)) volume 0 t ∧
    roughDeTurckPathSlice U t - roughDeTurckPathSlice U' t =
      ∫ s in 0..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s) := by
  intro F
  obtain ⟨hFc, A, B, _, _, hF⟩ := deturck_difference_weighted_forcing S hT hU hU' h₀ h₁ h₀' h₁'
  let p := -(1 + 2 * κ) / 2
  let q := -(3 * κ) / 2
  have hp : -1 < p := by dsimp only [p]; linarith
  have hq : -1 < q := by dsimp only [q]; linarith
  have hS : Ioo 0 t ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  let H (s : ℝ) := flatHeatEvolution (Real.toNNReal (t - s)) (F s)
  have hH : IntervalIntegrable H volume 0 t := by
    apply intervalIntegrable_of_rpow_difference_bound (A := A) (B := B)
      ht.1 hp hq
      (continuousOn_flatHeatEvolution_delay (hFc.mono hS) t)
    intro s hs
    exact (norm_apply_flatHeat_le (Real.toNNReal (t - s)) (F s)).trans (hF s (hS hs))
  refine ⟨hH, ?_⟩
  have ht' : t ∈ Ioc 0 (min T 1) := ⟨ht.1, le_min ht.2 (ht.2.trans hT₁)⟩
  have hInit := (deturck_trace_difference_value_tendsto S hκ ht' hU hU' hW hW' hEq hRep hRep').1
  exact eq_integral_from_zero_of_restarts hT ht.1 hH hInit
    (fun r hr => deturck_difference_positive_restart S hr.1 hr.2 ht.2 hU hU')


/-- Negative powers strictly above minus one at the two distinct time endpoints
are interval integrable. -/
theorem intervalIntegrable_two_endpoint_powers {t p q : ℝ} (ht : 0 < t)
    (hp : -1 < p) (hq : -1 < q) (hp₀ : p ≤ 0) (hq₀ : q ≤ 0) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ p * s ^ q) volume 0 t := by
  let m := t / 2
  let f (s : ℝ) := (t - s) ^ p * s ^ q
  have hm : 0 < m := half_pos ht
  have hmt : m < t := half_lt_self ht
  have hHalf : t - m = m := by dsimp only [m]; ring
  have hDelay : ContinuousOn (fun r : ℝ => t - r) (Ioo (0 : ℝ) t) :=
    continuousOn_const.sub continuousOn_id
  have hElapsed : ContinuousOn (fun r : ℝ => r) (Ioo (0 : ℝ) t) := continuousOn_id
  have hC : ContinuousOn f (Ioo 0 t) :=
    (hDelay.rpow_const (fun _ hs => Or.inl (sub_pos.mpr hs.2).ne')).mul
      (hElapsed.rpow_const (fun _ hs => Or.inl hs.1.ne'))
  have hL := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m) hq).const_mul (m ^ p)
  have hR : IntervalIntegrable (fun s => m ^ q * (t - s) ^ p) volume m t := by
    have hpBase := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m) hp
    have h := (hpBase.comp_sub_left t).symm.const_mul (m ^ q)
    simpa only [sub_zero, sub_sub_cancel] using h
  have left : IntervalIntegrable f volume 0 m := by
    refine hL.mono_fun' ?_ ?_
    · rw [uIoc_of_le hm.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (hC.mono (Ioo_subset_Ioo_right hmt.le)).aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le hm.le]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
      have hs' := hs.2.trans hmt.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs') _)
        (Real.rpow_nonneg hs.1.le _))]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hm (hHalf ▸ sub_le_sub_left hs.2 t) hp₀)
        (Real.rpow_nonneg hs.1.le _)
  have right : IntervalIntegrable f volume m t := by
    refine hR.mono_fun' ?_ ?_
    · rw [uIoc_of_le hmt.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (hC.mono (Ioo_subset_Ioo_left hm.le)).aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le hmt.le]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
      have hpos := hm.trans hs.1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        (Real.rpow_nonneg hpos.le _))]
      calc
        _ ≤ (t - s) ^ p * m ^ q := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hm hs.1.le hq₀)
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        _ = _ := mul_comm _ _
  exact left.trans right

private theorem continuousOn_delay_partial (j : Fin 2) {t : ℝ}
    (ε : ℝ≥0) {F : ℝ → C(Torus2, E)} (hF : ContinuousOn F (Ioo 0 t)) :
    ContinuousOn (fun r => flatHeatEvolutionPartial j ((ε : ℝ) + (t - r)) (F r)) (Ioo 0 t) := by
  rw [continuousOn_iff_continuous_domRestrict] at hF ⊢
  let d (r : Ioo (0 : ℝ) t) : Ioi (0 : ℝ) :=
    ⟨ε + (t - r), add_pos_of_nonneg_of_pos ε.property (sub_pos.mpr r.property.2)⟩
  have hd₀ : Continuous (fun r : Ioo (0 : ℝ) t => (ε : ℝ) + (t - r)) :=
    continuous_const.add (continuous_const.sub continuous_subtype_val)
  have hd : Continuous d := hd₀.subtype_mk _
  change Continuous (fun r : Ioo (0 : ℝ) t =>
    flatHeatEvolutionPartial j ((ε : ℝ) + (t - r)) (F r))
  exact (continuous_flatHeatEvolutionPartial_apply j).comp (hd.prodMk hF)

private theorem flatHeat_derivative_of_zero_Duhamel
    (j : Fin 2) {t p q A B : ℝ} (ht : 0 < t) (hp : -1 < p) (hq : -1 < q)
    (hp₀ : p ≤ 0) (hq₀ : q ≤ 0)
    {F : ℝ → C(Torus2, E)} (hF : ContinuousOn F (Ioo 0 t))
    (hFbound : ∀ s ∈ Ioo 0 t, ‖F s‖ ≤ A * s ^ p + B * s ^ q)
    {u : C(Torus2, E)} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hint : IntervalIntegrable
      (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (F s)) volume 0 t)
    (hEq : u = ∫ s in 0..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s)) :
    IntervalIntegrable (fun s => flatHeatEvolutionPartial j (t - s) (F s)) volume 0 t ∧
      ⟨torusPartial j u, continuous_torusPartial hu j⟩ =
        ∫ s in 0..t, flatHeatEvolutionPartial j (t - s) (F s) := by
  let J : C(Torus2, E) := ⟨torusPartial j u, continuous_torusPartial hu j⟩
  let G (ε : ℝ≥0) (s : ℝ) := flatHeatEvolutionPartial j ((ε : ℝ) + (t - s)) (F s)
  obtain ⟨C, hC, hK⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
  let M (s : ℝ) := C * (t - s) ^ (-(1 / 2 : ℝ)) * (A * s ^ p + B * s ^ q)
  have hb (ε : ℝ≥0) (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖G ε s‖ ≤ M s := by
    have hδ : 0 < t - s := sub_pos.mpr hs.2
    have hδε : 0 < (ε : ℝ) + (t - s) := add_pos_of_nonneg_of_pos ε.property hδ
    have hK' : ‖flatHeatEvolutionPartial (E := E) j ((ε : ℝ) + (t - s))‖ ≤
        C * (t - s) ^ (-(1 / 2 : ℝ)) :=
      (hK _ hδε).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ (le_add_of_nonneg_left ε.property) (by norm_num)) hC)
    have hM : 0 ≤ C * (t - s) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg hC (Real.rpow_nonneg hδ.le _)
    exact ((flatHeatEvolutionPartial j _).le_opNorm (F s)).trans
      (mul_le_mul hK' (hFbound s hs) (norm_nonneg _) hM)
  have hM : IntervalIntegrable M volume 0 t := by
    have h₁ := (intervalIntegrable_two_endpoint_powers ht (by norm_num : -1 < -(1 / 2 : ℝ))
      hp (by norm_num : -(1 / 2 : ℝ) ≤ 0) hp₀).const_mul (C * A)
    have h₂ := (intervalIntegrable_two_endpoint_powers ht (by norm_num : -1 < -(1 / 2 : ℝ))
      hq (by norm_num : -(1 / 2 : ℝ) ≤ 0) hq₀).const_mul (C * B)
    apply (h₁.add h₂).congr
    intro s hs
    dsimp only [M]
    ring
  have hMc := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hM
  have hG (ε : ℝ≥0) : ContinuousOn (G ε) (Ioo 0 t) :=
    continuousOn_delay_partial j ε hF
  have hGc (ε : ℝ≥0) : IntervalIntegrable (G ε) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr
    refine Integrable.mono hMc ((hG ε).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    exact (hb ε s hs).trans (Real.le_norm_self _)
  refine ⟨by simpa only [G, NNReal.coe_zero, zero_add] using hGc 0, ?_⟩
  have hPoint (s : ℝ) (hs : s ∈ Ioo 0 t) :
      Tendsto (fun ε => G ε s) (𝓝[>] (0 : ℝ≥0)) (𝓝 (G 0 s)) := by
    let d (ε : ℝ≥0) : Ioi (0 : ℝ) :=
      ⟨ε + (t - s), add_pos_of_nonneg_of_pos ε.property (sub_pos.mpr hs.2)⟩
    have hd₀ : Continuous (fun ε : ℝ≥0 => (ε : ℝ) + (t - s)) :=
      continuous_subtype_val.add continuous_const
    have hd : Continuous d := hd₀.subtype_mk _
    have hC' : Continuous (fun ε => G ε s) :=
      (continuous_flatHeatEvolutionPartial_apply j).comp (hd.prodMk continuous_const)
    exact hC'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε => ∫ s in 0..t, G ε s) (𝓝[>] (0 : ℝ≥0))
      (𝓝 (∫ s in 0..t, G 0 s)) := by
    simp only [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    apply tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ).restrict
      (Ioo 0 t)) M _ _ hMc _
    · exact Eventually.of_forall (fun ε => (hG ε).aestronglyMeasurable measurableSet_Ioo)
    · refine Eventually.of_forall (fun ε => ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hb ε s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hPoint s hs
  have hSmooth (ε : ℝ≥0) (hε : 0 < ε) :
      flatHeatEvolution ε J = ∫ s in 0..t, G ε s := by
    have he : (0 : ℝ) < ε := by exact_mod_cast hε
    rw [flatHeatEvolution_torusPartial_eq j he u hu, hEq,
      ← (flatHeatEvolutionPartial j (ε : ℝ)).intervalIntegral_comp_comm hint]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ht.le]
    intro s hs
    have h := flatHeatEvolutionPartial_comp_flatHeat j ε (Real.toNNReal (t - s)) he (F s)
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le)] at h
    exact h
  have hJ : Tendsto (fun ε => flatHeatEvolution ε J) (𝓝[>] (0 : ℝ≥0)) (𝓝 J) := by
    have h := (continuous_flatHeatEvolution J).continuousAt (x := (0 : ℝ≥0))
    simpa only [flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using
      h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
  have hNear : (fun ε => flatHeatEvolution ε J) =ᶠ[𝓝[>] (0 : ℝ≥0)]
      (fun ε => ∫ s in 0..t, G ε s) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using hSmooth ε hε
  change J = _
  simpa only [G, NNReal.coe_zero, zero_add] using tendsto_nhds_unique (hJ.congr' hNear) hlim

/-- Differentiated time-zero difference Duhamel identity in each spatial
coordinate, with the two singular time endpoints integrable. -/
theorem isDeTurckOn_difference_gradient_duhamel_from_zero
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    {U U' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Ioc 0 T) U) (hU' : IsDeTurckOn S (Ioc 0 T) U')
    {W W' : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hW' : IsContNegHolderOn (-κ) (Icc 0 T) W') (hEq : W 0 = W' 0)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (U s))
    (hRep' : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W' s) (U' s))
    {M₀ M₁ M₀' M₁' : ℝ}
    (h₀ : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U s x‖ ≤ M₀)
    (h₁ : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U s) x‖ ≤ M₁)
    (h₀' : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖U' s x‖ ≤ M₀')
    (h₁' : ∀ s ∈ Ioc 0 T, ∀ x j, s ^ ((1 + κ) / 2) * ‖torusPartial j (U' s) x‖ ≤ M₁')
    {t : ℝ} (ht : t ∈ Ioc 0 T) (j : Fin 2) :
    let F := fun s => roughDeTurckPathSlice (fun r => deturckNonlinear S (U r)) s -
      roughDeTurckPathSlice (fun r => deturckNonlinear S (U' r)) s
    IntervalIntegrable (fun s => flatHeatEvolutionPartial j (t - s) (F s)) volume 0 t ∧
    ∀ x : Torus2, torusPartial j (fun z => U t z - U' t z) x =
      (∫ s in 0..t, flatHeatEvolutionPartial j (t - s) (F s)) x := by
  intro F
  obtain ⟨hi, heq⟩ := isDeTurckOn_difference_duhamel_from_zero S hκ hκ₁ hT hT₁ hU hU'
    hW hW' hEq hRep hRep' h₀ h₁ h₀' h₁' ht
  obtain ⟨hFc, A, B, _, _, hF⟩ := deturck_difference_weighted_forcing S hT hU hU' h₀ h₁ h₀' h₁'
  let p := -(1 + 2 * κ) / 2
  let q := -(3 * κ) / 2
  have hp : -1 < p := by dsimp only [p]; linarith
  have hq : -1 < q := by dsimp only [q]; linarith
  have hp₀ : p ≤ 0 := by dsimp only [p]; linarith
  have hq₀ : q ≤ 0 := by dsimp only [q]; linarith
  have hS : Ioo 0 t ⊆ Ioc 0 T := fun _ h => ⟨h.1, h.2.le.trans ht.2⟩
  let u := roughDeTurckPathSlice U t - roughDeTurckPathSlice U' t
  have hs := isDeTurckOn_slice_smooth S hU ht
  have hs' := isDeTurckOn_slice_smooth S hU' ht
  have hUV : (u : Torus2 → OneFormVal 𝔤) = fun z => U t z - U' t z := by
    funext z
    simp only [u, ContinuousMap.sub_apply, roughDeTurckPathSlice_apply
      (continuous_of_continuous_comp_torusProj hs.continuous), roughDeTurckPathSlice_apply
      (continuous_of_continuous_comp_torusProj hs'.continuous)]
  have hSmooth : ContDiff ℝ 1 (u ∘ torusProj) := by
    rw [hUV]
    exact (hs.sub hs').of_le (by simp)
  obtain ⟨hI, hD⟩ := flatHeat_derivative_of_zero_Duhamel j ht.1 hp hq hp₀ hq₀
    (hFc.mono hS) (fun s hs => hF s (hS hs)) hSmooth hi heq
  refine ⟨hI, fun x => ?_⟩
  have h := congrArg (fun f : C(Torus2, OneFormVal 𝔤) => f x) hD
  change torusPartial j (u : Torus2 → OneFormVal 𝔤) x = _ at h
  rwa [hUV] at h



omit [CompleteSpace E] in
/-- The torus partial derivative distributes over subtraction of differentiable lifts. -/
theorem partial_sub_on_torus {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y - v y) x = torusPartial j u x - torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have h₁ := hu.differentiable (by simp) y
  have h₂ := hv.differentiable (by simp) y
  have h := h₁.hasFDerivAt.sub h₂.hasFDerivAt
  change HasFDerivAt ((fun z => u z - v z) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj h₁,
    torusPartial_torusProj h₂, h.fderiv]
  rfl

/-- The spatial derivative of the actual positive-time restarted DeTurck
Duhamel formula, including the derivative of the starting slice. -/
theorem isDeTurckOn_gradient_duhamel_on_positive_window
    (S : YMHSetting n 𝔤 V) {a t T : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ T)
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsDeTurckOn S (Ioc 0 T) U)
    (j : Fin 2) :
    let u := roughDeTurckPathSlice U
    let F := roughDeTurckPathSlice (fun s => deturckNonlinear S (U s))
    IntervalIntegrable (fun s => flatHeatEvolutionPartial j (t - s) (F s)) volume a t ∧
      ∀ x, torusPartial j (U t) x = flatHeatEvolutionPartial j (t - a) (u a) x +
        (∫ s in a..t, flatHeatEvolutionPartial j (t - s) (F s)) x := by
  intro u F
  let d := t - a
  have hd : 0 < d := sub_pos.mpr hat
  have hEnd : a + d = t := by dsimp [d]; ring
  obtain ⟨hF, hRestart⟩ := deturck_forcing_and_restart S ha hat ht hU
  let Fa (r : ℝ) := F (a + r)
  have hFa : ContinuousOn Fa (Icc 0 d) := by
    apply hF.comp (continuous_const.add continuous_id).continuousOn
    intro r hr
    change a ≤ a + r ∧ a + r ≤ t
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let Fc : C(Icc (0 : ℝ) d, C(Torus2, OneFormVal 𝔤)) :=
    ⟨fun r : Icc (0 : ℝ) d => Fa r, continuousOn_iff_continuous_domRestrict.mp hFa⟩
  have hFaB (r : ℝ) (hr : r ∈ Ioo 0 d) : ‖Fa r‖ ≤ ‖Fc‖ * r ^ (0 : ℝ) + 0 * r ^ (0 : ℝ) := by
    simp only [Real.rpow_zero, mul_one, add_zero]
    exact Fc.norm_coe_le_norm ⟨r, Ioo_subset_Icc_self hr⟩
  let u₀ := flatHeatEvolution (Real.toNNReal d) (u a)
  have hu₀ : ContDiff ℝ 1 (u₀ ∘ torusProj) := by
    have h := (contDiffOn_flatHeatEvolution_positive (u a)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun y : Fin 2 → ℝ => (d, y)) univ (Ioi 0 ×ˢ univ) by
        intro y _
        exact ⟨hd, mem_univ _⟩)
    exact (contDiffOn_univ.mp h).of_le (by simp)
  have hUs := isDeTurckOn_slice_smooth S hU ⟨ha.trans hat, ht⟩
  have huval : (u t : Torus2 → OneFormVal 𝔤) = U t :=
    funext (roughDeTurckPathSlice_apply (continuous_of_continuous_comp_torusProj hUs.continuous))
  have hu : ContDiff ℝ 1 ((u t : Torus2 → OneFormVal 𝔤) ∘ torusProj) := by
    rw [huval]
    exact hUs.of_le (by simp)
  let v := u t - u₀
  have hv : ContDiff ℝ 1 (v ∘ torusProj) := hu.sub hu₀
  let G (s : ℝ) := flatHeatEvolution (Real.toNNReal (t - s)) (F s)
  let G' (s : ℝ) := flatHeatEvolutionPartial j (t - s) (F s)
  have hGshift (r : ℝ) : G (a + r) = flatHeatEvolution (Real.toNNReal (d - r)) (Fa r) := by
    dsimp only [G, Fa, d]
    rw [show t - (a + r) = t - a - r by ring]
  have hG'shift (r : ℝ) : G' (a + r) = flatHeatEvolutionPartial j (d - r) (Fa r) := by
    dsimp only [G', Fa, d]
    rw [show t - (a + r) = t - a - r by ring]
  have hvEq : v = ∫ r in 0..d, flatHeatEvolution (Real.toNNReal (d - r)) (Fa r) := by
    simp only [← hGshift, intervalIntegral.integral_comp_add_left, add_zero, hEnd]
    change u t - u₀ = ∫ r in a..t, G r
    have h := congrArg (fun z => z - u₀) hRestart
    change u t - u₀ = (u₀ + ∫ r in a..t, G r) - u₀ at h
    simpa only [add_sub_cancel_left] using h
  have hKcont := continuousOn_flatHeatEvolution_delay hFa d
  obtain ⟨hI, hDeriv⟩ := flatHeat_derivative_of_zero_Duhamel j hd
    (show -1 < (0 : ℝ) by norm_num) (show -1 < (0 : ℝ) by norm_num) le_rfl le_rfl
    (hFa.mono Ioo_subset_Icc_self) hFaB hv (hKcont.intervalIntegrable_of_Icc hd.le) hvEq
  have hI' : IntervalIntegrable G' volume a t := by
    simp only [← hG'shift] at hI
    have h := hI.comp_add_left (-a)
    rw [show (0 : ℝ) - -a = a by ring, show d - -a = t by dsimp [d]; ring] at h
    simpa only [← add_assoc, add_neg_cancel, zero_add] using h
  refine ⟨hI', fun x => ?_⟩
  have h := congrArg (fun f : C(Torus2, OneFormVal 𝔤) => f x) hDeriv
  change torusPartial j (v : Torus2 → OneFormVal 𝔤) x = _ at h
  have hShift : (∫ r in 0..d, flatHeatEvolutionPartial j (d - r) (Fa r)) =
      ∫ r in a..t, G' r := by
    simp only [← hG'shift, intervalIntegral.integral_comp_add_left, add_zero, hEnd]
  rw [hShift] at h
  change torusPartial j (fun y => (u t) y - u₀ y) x = (∫ r in a..t, G' r) x at h
  rw [partial_sub_on_torus hu hu₀, huval] at h
  have hCast : ((Real.toNNReal d : ℝ≥0) : ℝ) = d := Real.coe_toNNReal _ hd.le
  have hK := flatHeatEvolutionPartial_eq_torusPartial j (t := Real.toNNReal d)
    (show (0 : ℝ) < Real.toNNReal d by rwa [hCast]) (u a) x
  rw [hCast] at hK
  change flatHeatEvolutionPartial j d (u a) x = torusPartial j u₀ x at hK
  rw [← hK] at h
  exact (eq_add_of_sub_eq h).trans (add_comm _ _)

end YangMillsGlobal.Proofs.RoughDeTurckResearch
